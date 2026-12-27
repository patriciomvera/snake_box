import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s24603 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 918836587625283642) (lf 155659) (lf 155659)) (node (lf 1400971) (lf 8855364999165921312826) (lf 1400971) (lf 1400971)) (node (lf 114912858267791) (lf 6789140486433576091660) (lf 114912858267791) (lf 114912858267791)) (lf 8121147447)) (node (node (lf 11476770955) (lf 1035953265466703877) (lf 11476770955) (lf 11476770955)) (node (lf 31339638464533) (lf 1144027563506466894) (lf 31339638464533) (lf 31339638464533)) (node (lf 139103053766861) (lf 1153012774138593302) (lf 139103053766861) (lf 139103053766861)) (lf 3244301)) (node (node (lf 12282159251) (lf 8855274919476792344620) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 124804502126612) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870068535266394310) (lf 990906278237306916) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260753)) (node (node (lf 2617548835) (lf 8855419039062914973748) (lf 2617548835) (lf 2617548835)) (node (lf 1035937878814244998) (lf 1022424879364341808) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676941) (lf 1153040264614051902) (lf 15906676941) (lf 15906676941)) (lf 3539327))) (node (node (node (lf 1597603) (lf 1144016568860000314) (lf 1597603) (lf 1597603)) (node (lf 1062946280693907596) (lf 1035930176930496570) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396716465226405969936) (lf 990910674673270796) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 1024123)) (node (node (lf 1171471) (lf 126452763656294) (lf 1171471) (lf 1171471)) (node (lf 34638441930791) (lf 9298194966416557129828) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827023) (lf 792718200034033690) (lf 1827023) (lf 1827023)) (lf 3293463)) (node (node (lf 14563877013) (lf 9371927868729675431980) (lf 14563877013) (lf 14563877013)) (node (lf 12819325111) (lf 1022408384944848918) (lf 12819325111) (lf 12819325111)) (node (lf 108807751456828358694338600) (lf 7231952435987167510576) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490139)) (node (node (lf 99517413531813) (lf 1135006070466347060) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399365) (lf 140749837197368) (lf 14027399365) (lf 14027399365)) (node (lf 17114718439) (lf 1153043563685855302) (lf 17114718439) (lf 17114718439)) (lf 1035922481355735084))) (node (node (node (lf 1237127) (lf 1144026464598868044) (lf 1237127) (lf 1237127)) (node (lf 1071961176328683662) (lf 9298140910026889052236) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 22817734724) (lf 1153022669206519822) (lf 22817734724) (lf 22817734724)) (lf 14093884496544902529118)) (node (node (lf 5436088337) (lf 139646433427461) (lf 5436088337) (lf 5436088337)) (node (lf 135802505322647) (lf 124807724097604) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060556402896) (lf 999895880608120864) (lf 122060556402896) (lf 122060556402896)) (lf 3162411)) (node (node (lf 14698111115) (lf 7527091336166825705524) (lf 14698111115) (lf 14698111115)) (node (lf 466993) (lf 124805710135328) (lf 466993) (lf 466993)) (node (lf 909355) (lf 8191246178216592326704) (lf 909355) (lf 909355)) (lf 3457387)) (node (node (lf 8486322021408760414342) (lf 9371864823832450269238) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893198019) (lf 140752723673156) (lf 13893198019) (lf 13893198019)) (lf 141303419314385) (lf 927840488345157684))) (node (node (node (lf 1384581) (lf 1144027564110495822) (lf 1384581) (lf 1384581)) (node (lf 92484965266054652776169490) (lf 9372081008709192351820) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 991321) (lf 990882087907393556) (lf 991321) (lf 991321)) (lf 3162371)) (node (node (lf 12013707411) (lf 9297969755648862617644) (lf 12013707411) (lf 12013707411)) (node (lf 101717107974313) (lf 140752723214348) (lf 101717107974313) (lf 101717107974313)) (node (lf 13134568226422340206660) (lf 140751984590880) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3195205)) (node (node (lf 12819062935) (lf 9371783757939645825076) (lf 12819062935) (lf 12819062935)) (node (lf 112713432342723) (lf 1022425978070679588) (lf 112713432342723) (lf 112713432342723)) (node (lf 1941613) (lf 8191246182614638837816) (lf 1941613) (lf 1941613)) (lf 3473785)) (node (node (lf 12416524453) (lf 9298239977124063477814) (lf 12416524453) (lf 12416524453)) (node (lf 8117504253868195217548) (lf 124809469722718) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023651) (lf 1144013270459334708)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981886982274367546) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3020251173) (lf 8412697184591615311930) (lf 3020251173) (lf 3020251173)) (node (lf 8191291231262545068174) (lf 8191093036038052151308) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 974951)) (node (node (lf 1155085) (lf 1080989263955099748) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 9298185953719744233562) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810637) (lf 7969786155846221561878) (lf 1810637) (lf 1810637)) (lf 3162383)) (node (node (lf 3825410071) (lf 7600977387255553949740) (lf 3825410071) (lf 3825410071)) (node (lf 3959857197) (lf 1022418280415428628) (lf 3959857197) (lf 3959857197)) (node (lf 9076870067985174806694) (lf 8191327236412815376420) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424597)) (node (node (lf 11476967587) (lf 8486529193584326639668) (lf 11476967587) (lf 11476967587)) (node (lf 5436416071) (lf 1130517867491098672) (lf 5436416071) (lf 5436416071)) (node (lf 15906480301) (lf 8191246189211708604484) (lf 15906480301) (lf 15906480301)) (lf 9060679685))) (node (node (node (lf 303109) (lf 927853682484691020) (lf 303109) (lf 303109)) (node (lf 11879669903) (lf 9298239979323086733370) (lf 11879669903) (lf 11879669903)) (node (lf 16174948559) (lf 1153003977508569102) (lf 16174948559) (lf 16174948559)) (lf 2072827)) (node (node (lf 1171595) (lf 1135033558995271782) (lf 1171595) (lf 1171595)) (node (lf 30239992635415) (lf 1135032458745413732) (lf 30239992635415) (lf 30239992635415)) (node (lf 17114587343) (lf 8191147086930162090010) (lf 17114587343) (lf 17114587343)) (lf 3211553)) (node (node (lf 50031738707979) (lf 9298185928430976794668) (lf 50031738707979) (lf 50031738707979)) (node (lf 17114325179) (lf 1022435872735952918) (lf 17114325179) (lf 17114325179)) (node (lf 1080992019110461640) (lf 1153022671488221232) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375461)) (node (node (lf 8412526037914533249156) (lf 7600896327959819272246) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638077641) (lf 1022425979815510078) (lf 15638077641) (lf 15638077641)) (node (lf 2089199) (lf 999920077514719312) (lf 2089199) (lf 2089199)) (lf 94566053412869))) (node (node (node (lf 335879) (lf 1026933973798649934) (lf 335879) (lf 335879)) (node (lf 11879686313) (lf 1026932873280389196) (lf 11879686313) (lf 11879686313)) (node (lf 6376071239) (lf 1153030365788028942) (lf 6376071239) (lf 6376071239)) (lf 115457101795695841518534718)) (node (node (lf 14026940559) (lf 1144052852273938437) (lf 14026940559) (lf 14026940559)) (node (lf 9076626847213796245654) (lf 124803965255692) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140752254075088) (lf 120958627545120) (lf 140752254075088) (lf 140752254075088)) (lf 3522869)) (node (node (lf 14698373275) (lf 8486322028001467220020) (lf 14698373275) (lf 14698373275)) (node (lf 1441185969377509408) (lf 124807723647008) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 109412288176133264657432618) (lf 1153035865627951152) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3441009)) (node (node (lf 3825541159) (lf 9298086854736732602422) (lf 3825541159) (lf 3825541159)) (node (lf 14698504331) (lf 1044959921408114758) (lf 14698504331) (lf 14698504331)) (lf 9445818464107210014928) (lf 1035926877187244037))) (node (node (node (lf 1646737) (lf 1035947770123173978) (lf 1646737) (lf 1646737)) (node (lf 12148170899) (lf 981897976518230094) (lf 12148170899) (lf 12148170899)) (node (lf 1558312547588464714) (lf 8191147083631627206676) (lf 1558312547588464714) (lf 1558312547588464714)) (lf 3416479)) (node (node (lf 12013756563) (lf 7600878308063751618604) (lf 12013756563) (lf 12013756563)) (node (lf 101717040857240) (lf 1022407284896333838) (lf 101717040857240) (lf 101717040857240)) (node (lf 13134568224772871192612) (lf 1153012775078117412) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3342663)) (node (node (lf 14966841499) (lf 8855355988668131672116) (lf 14966841499) (lf 14966841499)) (node (lf 8412634141899923931268) (lf 1022418281623388198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584194605) (lf 8191327247407931654200) (lf 7584194605) (lf 7584194605)) (lf 3375485)) (node (node (lf 15637881001) (lf 9372080996614564446262) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898083468) (lf 17181728988) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1859795) (lf 927841587856785462)))) (node (node (node (node (lf 1597573) (lf 1026922978682372154) (lf 1597573) (lf 1597573)) (node (lf 3288702989) (lf 9298140900131284402234) (lf 3288702989) (lf 3288702989)) (node (lf 8781650092016033906830) (lf 7969786150348663422988) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17114783927)) (node (node (lf 9887797121270128132100) (lf 1135032459349426276) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1098979476296319140) (lf 9371981937213971415130) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6376087631) (lf 7969822184643240591382) (lf 6376087631) (lf 6376087631)) (lf 3178773)) (node (node (lf 5972893717) (lf 9298077842039919706156) (lf 5972893717) (lf 5972893717)) (node (lf 1024053) (lf 1022435872601735188) (lf 1024053) (lf 1024053)) (node (lf 66528037642343) (lf 6789194543922755797030) (lf 66528037642343) (lf 66528037642343)) (lf 3359063)) (node (node (lf 55528894308389) (lf 9371972909123995729972) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047028805) (lf 140752723509296) (lf 7047028805) (lf 7047028805)) (node (lf 7584211023) (lf 999920076709412932) (lf 7584211023) (lf 7584211023)) (lf 837764097616855084))) (node (node (node (lf 1351813) (lf 1035940073541779532) (lf 1351813) (lf 1351813)) (node (lf 12819243151) (lf 9372080998813587701818) (lf 12819243151) (lf 12819243151)) (node (lf 14027432081) (lf 6494001589552452780046) (lf 14027432081) (lf 14027432081)) (lf 2072701)) (node (node (lf 1140973581) (lf 1135039056553410672) (lf 1140973581) (lf 1140973581)) (node (lf 101717107957911) (lf 9372026979807314968678) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967054545) (lf 999920073890840602) (lf 14967054545) (lf 14967054545)) (lf 3195173)) (node (node (lf 1270064576834265098) (lf 9371981911925203976236) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 17114325175) (lf 124804904779802) (lf 17114325175) (lf 17114325175)) (node (lf 1080992019110232232) (lf 8191210149419573297200) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3506533)) (node (node (lf 10847144904496058220550) (lf 8855274924974350483510) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302231115) (lf 140752723623998) (lf 5302231115) (lf 5302231115)) (node (lf 62129856913457) (lf 999920078051590232) (lf 62129856913457) (lf 62129856913457)) (lf 1135001673158066220))) (node (node (node (lf 79791760605869320014184452) (lf 1080977169192976462) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 16174686353) (lf 1035940072535146572) (lf 16174686353) (lf 16174686353)) (node (lf 7986733127) (lf 675621310113693716) (lf 7986733127) (lf 7986733127)) (lf 9445881521099733975230)) (node (node (lf 936845489248256140) (lf 6715425585324827770924) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 31339772813353) (lf 1130500272888872972) (lf 31339772813353) (lf 31339772813353)) (node (lf 811075) (lf 972881979022753824) (lf 811075) (lf 811075)) (lf 3391803)) (node (node (lf 14832279693) (lf 7527109350565335220276) (lf 14832279693) (lf 14832279693)) (node (lf 13624713411) (lf 15235514400) (lf 13624713411) (lf 13624713411)) (node (lf 1941675) (lf 1153043562209460272) (lf 1941675) (lf 1941675)) (lf 3391859)) (node (node (lf 3825606697) (lf 981884782378696758) (lf 3825606697) (lf 3825606697)) (node (lf 44535388872717) (lf 124809335406672) (lf 44535388872717) (lf 44535388872717)) (lf 9445818464106941382832) (lf 98964099989509))) (node (node (node (lf 7379454317793767374980) (lf 119855693889626) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550824099) (lf 8855464089352839921742) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029675210) (lf 990893083023835156) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178761)) (node (node (lf 3556941843) (lf 8855256905078282829868) (lf 3556941843) (lf 3556941843)) (node (lf 1531963) (lf 1022424877082640398) (lf 1531963) (lf 1531963)) (node (lf 8707908163813707907236) (lf 7969822192339821985828) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3490125)) (node (node (lf 14966841487) (lf 8043708256622689763380) (lf 14966841487) (lf 14966841487)) (node (lf 1630279) (lf 1022435873809694758) (lf 1630279) (lf 1630279)) (node (lf 8389501005) (lf 1153043562746331192) (lf 8389501005) (lf 8389501005)) (lf 3473789)) (node (node (lf 3959775267) (lf 8486421110491804434490) (lf 3959775267) (lf 3959775267)) (node (lf 44535523106831) (lf 140754334580840) (lf 44535523106831) (lf 44535523106831)) (lf 16980549861) (lf 1080963975053443126)))) (node (node (node (node (lf 1597575) (lf 102263642062906) (lf 1597575) (lf 1597575)) (node (lf 130304007577741) (lf 1026922977675739194) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843418129) (lf 7969876222341210996748) (lf 62127843418129) (lf 62127843418129)) (lf 66527500640313)) (node (node (lf 11611021453) (lf 1080990361923141637) (lf 11611021453) (lf 11611021453)) (node (lf 1098979476296204436) (lf 1135026961187274842) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14967070927) (lf 1153035863883120662) (lf 14967070927) (lf 14967070927)) (lf 3162391)) (node (node (lf 10268893333) (lf 8412697176895033917484) (lf 10268893333) (lf 10268893333)) (node (lf 4228341815) (lf 140752723279892) (lf 4228341815) (lf 4228341815)) (node (lf 66527500738633) (lf 1153025969352065062) (lf 66527500738633) (lf 66527500738633)) (lf 3359067)) (node (node (lf 88255274414891845003001860) (lf 9371981916323250487348) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512069) (lf 972878681226281016) (lf 13490512069) (lf 13490512069)) (node (lf 16175194343) (lf 1153035867104346182) (lf 16175194343) (lf 16175194343)) (lf 981879285692973100))) (node (node (node (lf 188423) (lf 112159246712908) (lf 188423) (lf 188423)) (node (lf 1071961176731369638) (lf 9371873843126332932172) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14698569923) (lf 7674638246268285353998) (lf 14698569923) (lf 14698569923)) (lf 1153060609606975708)) (node (node (lf 2214731789) (lf 138546787581957) (lf 2214731789) (lf 2214731789)) (node (lf 101717107859607) (lf 1135039055815180400) (lf 101717107859607) (lf 101717107859607)) (node (lf 17248788697) (lf 891809487940616224) (lf 17248788697) (lf 17248788697)) (lf 3162407)) (node (node (lf 1794203) (lf 1135001672419835948) (lf 1794203) (lf 1794203)) (node (lf 516129) (lf 1022424877887946778) (lf 516129) (lf 516129)) (node (lf 893003) (lf 8191237171017337569328) (lf 893003) (lf 893003)) (lf 3457383)) (node (node (lf 12282290339) (lf 8043699250522946633782) (lf 12282290339) (lf 12282290339)) (node (lf 13893214411) (lf 1022435875822960708) (lf 13893214411) (lf 13893214411)) (node (lf 13577312605488510795824) (lf 1153049062854688862) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 819754097288069172))) (node (node (node (lf 1384583) (lf 113258758340686) (lf 1384583) (lf 1384583)) (node (lf 3691421747) (lf 9298239989218691383372) (lf 3691421747) (lf 3691421747)) (node (lf 1540295950055702550) (lf 120956211429396) (lf 1540295950055702550) (lf 1540295950055702550)) (lf 17249067261)) (node (node (lf 1812127763) (lf 8043591158634331406380) (lf 1812127763) (lf 1812127763)) (node (lf 8120639541) (lf 1022431474018287628) (lf 8120639541) (lf 8120639541)) (node (lf 1859747) (lf 140750642249760) (lf 1859747) (lf 1859747)) (lf 3522881)) (node (node (lf 14765211788) (lf 8486340042399976734772) (lf 14765211788) (lf 14765211788)) (node (lf 14161633475) (lf 1022408385884373028) (lf 14161633475) (lf 14161633475)) (node (lf 1859787) (lf 1153025970560024632) (lf 1859787) (lf 1859787)) (lf 3375481)) (node (node (lf 11879653543) (lf 9298185933928534933558) (lf 11879653543) (lf 11879653543)) (node (lf 12249124496039062568972) (lf 124809335472216) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2056437) (lf 1135006071204577332))) (node (node (node (lf 1812062219) (lf 1144034160575987717) (lf 1812062219) (lf 1812062219)) (node (lf 3557187605) (lf 1080977168320561230) (lf 3557187605) (lf 3557187605)) (node (lf 9224371956382669815962) (lf 999920073488187412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293449)) (node (node (lf 810731505810817156) (lf 7527109346167288709164) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1126004372998078634) (lf 124809334865934) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 108203214782563847118798918) (lf 8191237164420267802660) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490127)) (node (node (lf 122058542629006) (lf 9298086853637220974644) (lf 122058542629006) (lf 122058542629006)) (node (lf 98531217785703672605851654) (lf 140752723427366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980517101) (lf 1153035866567475262) (lf 16980517101) (lf 16980517101)) (lf 3408255)) (node (node (lf 12550774955) (lf 9371864826031473524794) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644900102929465414) (lf 6493929530858903093260) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2023543) (lf 1135007170581987382))))) (node (node (node (node (node (lf 286731) (lf 927843786745823290) (lf 286731) (lf 286731)) (node (lf 12550758563) (lf 927843785873408058) (lf 12550758563) (lf 12550758563)) (node (lf 113813078204559) (lf 7231862344203410636812) (lf 113813078204559) (lf 113813078204559)) (lf 8523800679)) (node (node (lf 13624254603) (lf 1035953267547095140) (lf 13624254603) (lf 13624254603)) (node (lf 3557072917) (lf 9372081009808703979598) (lf 3557072917) (lf 3557072917)) (node (lf 14832853197) (lf 7231916392896497319958) (lf 14832853197) (lf 14832853197)) (lf 3260685)) (node (node (lf 819738705199775878) (lf 837764096744439852) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 483381) (lf 1022407285298987028) (lf 483381) (lf 483381)) (node (lf 9076870068535266394278) (lf 8191291207615796346916) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342673)) (node (node (lf 2885984291) (lf 981883682867068980) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177416278150) (lf 1130511270421233712) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906676909) (lf 999920076306759742) (lf 15906676909) (lf 15906676909)) (lf 100064618266629))) (node (node (node (lf 7158066364012550996100) (lf 1144016568389681159) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062944631225090188) (lf 9298194943326812946490) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448525) (lf 999920072951316492) (lf 14027448525) (lf 14027448525)) (lf 1040507)) (node (node (lf 1215980696489771014) (lf 126452897874022) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 34638441930775) (lf 9371981942711529554020) (lf 34638441930775) (lf 34638441930775)) (node (lf 2089183) (lf 7231916395095520575514) (lf 2089183) (lf 2089183)) (lf 3162395)) (node (node (lf 14564139161) (lf 8486529189186280128556) (lf 14564139161) (lf 14564139161)) (node (lf 12819325111) (lf 1022413882503069718) (lf 12819325111) (lf 12819325111)) (node (lf 108807751488355205487591464) (lf 7674674293757002055728) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3539291)) (node (node (lf 125906229502117) (lf 1144013269855305780) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270277) (lf 140752723574840) (lf 14564270277) (lf 14564270277)) (node (lf 16040911055) (lf 1153049061244076102) (lf 16040911055) (lf 16040911055)) (lf 1080958477495304236))) (node (node (node (lf 1368199) (lf 981897977390645326) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 9371927886321861476428) (lf 1450033) (lf 1450033)) (node (lf 22817734676) (lf 7305793436785970806798) (lf 22817734676) (lf 22817734676)) (lf 14093884496544902529086)) (node (node (lf 5436219409) (lf 139646903238776) (lf 5436219409) (lf 5436219409)) (node (lf 135801968320663) (lf 1022395190134030348) (lf 135801968320663) (lf 135801968320663)) (node (lf 140752388325592) (lf 140749299908640) (lf 140752388325592) (lf 140752388325592)) (lf 3277107)) (node (node (lf 14698373275) (lf 7600878312461798129716) (lf 14698373275) (lf 14698373275)) (node (lf 466977) (lf 124806381305888) (lf 466977) (lf 466977)) (node (lf 811083) (lf 1153030368069730352) (lf 811083) (lf 811083)) (lf 3285391)) (node (node (lf 1384489) (lf 8043708257722201391158) (lf 1384489) (lf 1384489)) (node (lf 14698537163) (lf 1022435875957178438) (lf 14698537163) (lf 14698537163)) (lf 141303419314353) (lf 981883683739484212))) (node (node (node (lf 1646725) (lf 1026940570734198874) (lf 1646725) (lf 1646725)) (node (lf 12282405043) (lf 8412697195586731589710) (lf 12282405043) (lf 12282405043)) (node (lf 8120901657) (lf 8191093040436098662420) (lf 8120901657) (lf 8120901657)) (lf 3195139)) (node (node (lf 14161191059) (lf 9371756731943835041836) (lf 14161191059) (lf 14161191059)) (node (lf 101717107974297) (lf 1022398488803180558) (lf 101717107974297) (lf 101717107974297)) (node (lf 13134568226422340206628) (lf 122060555403296) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3293509)) (node (node (lf 14966546583) (lf 8043699249423435006004) (lf 14966546583) (lf 14966546583)) (node (lf 125907571876035) (lf 124809335046180) (lf 125907571876035) (lf 125907571876035)) (node (lf 7584194661) (lf 1153030368606601272) (lf 7584194661) (lf 7584194661)) (lf 3506553)) (node (node (lf 15637749925) (lf 9372026953419035902006) (lf 15637749925) (lf 15637749925)) (node (lf 8707800064226900869260) (lf 138003609256030) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023635) (lf 837769595174993974)))) (node (node (node (node (lf 1138821) (lf 981886979388424199) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 8486484160886587736122) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781587041621250719886) (lf 1153011673955860492) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 7986798647)) (node (node (lf 9887652990688889487364) (lf 125352379449349) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 134702591025301) (lf 9371972930014716657754) (lf 134702591025301) (lf 134702591025301)) (node (lf 2072797) (lf 8191147084731138834454) (lf 2072797) (lf 2072797)) (lf 3211535)) (node (node (lf 5972893719) (lf 8043699245025388494892) (lf 5972893719) (lf 5972893719)) (node (lf 8389091381) (lf 1022424877485293588) (lf 8389091381) (lf 8389091381)) (node (lf 1908841) (lf 999920074561929252) (lf 1908841) (lf 1908841)) (lf 3473749)) (node (node (lf 8338730055520019054755) (lf 8855464075059188760628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028807) (lf 1022435874480783408) (lf 7047028807) (lf 7047028807)) (node (lf 1957999) (lf 8191291225207982391364) (lf 1957999) (lf 1957999)) (lf 810742499852582956))) (node (node (node (lf 565253) (lf 981896877879017548) (lf 565253) (lf 565253)) (node (lf 12819243175) (lf 9372026955618059157562) (lf 12819243175) (lf 12819243175)) (node (lf 14027432137) (lf 792711602964267022) (lf 14027432137) (lf 14027432137)) (lf 2089211)) (node (node (lf 13892706443) (lf 1144040758115811430) (lf 13892706443) (lf 13892706443)) (node (lf 34638307581975) (lf 1144039658134372452) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967087321) (lf 1153018271965249562) (lf 14967087321) (lf 14967087321)) (lf 3244321)) (node (node (lf 1270046982567772170) (lf 9371972904725949218860) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 17114325179) (lf 124809334931478) (lf 17114325179) (lf 17114325179)) (node (lf 1080992019110461608) (lf 7305766433879904206896) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3391845)) (node (node (lf 8412526040113757855876) (lf 8043618185729653817398) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15638143177) (lf 1022431477373730878) (lf 15638143177) (lf 15638143177)) (node (lf 1958095) (lf 140752254009424) (lf 1958095) (lf 1958095)) (lf 94566926450732))) (node (node (node (lf 204817) (lf 1035941170838618117) (lf 204817) (lf 204817)) (node (lf 11879686289) (lf 9298185946023162839116) (lf 11879686289) (lf 11879686289)) (node (lf 7986733145) (lf 1153035863346249742) (lf 7986733145) (lf 7986733145)) (lf 141304358756543)) (node (node (lf 11879456909) (lf 1144052852743716988) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 1022407284762116108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 999900278654697504) (lf 1859683) (lf 1859683)) (lf 3408183)) (node (node (lf 10403094669) (lf 8855256909476329340980) (lf 10403094669) (lf 10403094669)) (node (lf 4765294659) (lf 124807857881120) (lf 4765294659) (lf 4765294659)) (node (lf 1958125) (lf 8191327243009885143088) (lf 1958125) (lf 1958125)) (lf 3457393)) (node (node (lf 7046766631) (lf 8412697182392592056374) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 140750776721478) (lf 1679437) (lf 1679437)) (lf 9445818464107210014896) (lf 1035926879268028468))) (node (node (node (lf 1384601) (lf 1080983766262743130) (lf 1384601) (lf 1384601)) (node (lf 12550856883) (lf 9298140911126400680014) (lf 12550856883) (lf 12550856883)) (node (lf 1558312547588464666) (lf 1153018271562596372) (lf 1558312547588464666) (lf 1558312547588464666)) (lf 3514795)) (node (node (lf 14161240211) (lf 8043600165833586163756) (lf 14161240211) (lf 14161240211)) (node (lf 833265998702641304) (lf 1022408384407977998) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 128108474179749) (lf 1153018272636338212) (lf 128108474179749) (lf 128108474179749)) (lf 3375437)) (node (node (lf 12819030159) (lf 918833288083767348) (lf 12819030159) (lf 12819030159)) (node (lf 1026930679425286276) (lf 1022421580158320678) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8389501029) (lf 1153040264211398712) (lf 8389501029) (lf 8389501029)) (lf 3391869)) (node (node (lf 1400875) (lf 7600977394952135344186) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 140752387334238) (lf 1695823) (lf 1695823)) (lf 1859763) (lf 1026920779524898870)))) (node (node (node (node (lf 1138823) (lf 1080966174076698682) (lf 1138823) (lf 1138823)) (node (lf 3020201997) (lf 9371927876426256826426) (lf 3020201997) (lf 3020201997)) (node (lf 1712209) (lf 1153018271025725452) (lf 1712209) (lf 1712209)) (lf 16577781943)) (node (node (lf 9887797121270329483268) (lf 1135032459483644004) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1098979476296319124) (lf 1080983765390327898) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8523604059) (lf 8191183113528157863958) (lf 8523604059) (lf 8523604059)) (lf 3195157)) (node (node (lf 3825475609) (lf 9371864818334892130348) (lf 3825475609) (lf 3825475609)) (node (lf 1024045) (lf 124809334915092) (lf 1024045) (lf 1024045)) (node (lf 66527500755017) (lf 7231916401692590342182) (lf 66527500755017) (lf 66527500755017)) (lf 3408215)) (node (node (lf 55528894341157) (lf 8855473082258443518004) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973352521) (lf 140749300523056) (lf 5973352521) (lf 5973352521)) (node (lf 8523735143) (lf 140752253911108) (lf 8523735143) (lf 8523735143)) (lf 918828890909671468))) (node (node (node (lf 1613957) (lf 1080976069681348684) (lf 1613957) (lf 1613957)) (node (lf 16040583345) (lf 8043708269816829296716) (lf 16040583345) (lf 16040583345)) (node (lf 16174948553) (lf 7010555459613533536270) (lf 16174948553) (lf 16174948553)) (lf 208915598884972)) (node (node (lf 2214731791) (lf 1144046255673950320) (lf 2214731791) (lf 2214731791)) (node (lf 105015777091751) (lf 1135033558257041510) (lf 105015777091751) (lf 105015777091751)) (node (lf 17248805081) (lf 828759092217905184) (lf 17248805081) (lf 17248805081)) (lf 3227941)) (node (node (lf 1269907) (lf 1080958476622889004) (lf 1269907) (lf 1269907)) (node (lf 2089151) (lf 1022407285701640218) (lf 2089151) (lf 2089151)) (node (lf 1080992018976014504) (lf 1153025970023153712) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3359079)) (node (node (lf 88859811120682653817520134) (lf 837769594302578742) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107537483) (lf 140754334236734) (lf 6107537483) (lf 6107537483)) (node (lf 62129454063665) (lf 140752254074968) (lf 62129454063665) (lf 62129454063665)) (lf 1144008872278605868))) (node (node (node (lf 1106053) (lf 1080977169327194190) (lf 1106053) (lf 1106053)) (node (lf 132503030833297) (lf 9298194953222417596492) (lf 132503030833297) (lf 132503030833297)) (node (lf 6375923735) (lf 7969669061156398088212) (lf 6375923735) (lf 6375923735)) (lf 9445881521099197104318)) (node (node (lf 1204243) (lf 6862999537914772619308) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 828739303894351884) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876195) (lf 120959030247456) (lf 1876195) (lf 1876195)) (lf 3440955)) (node (node (lf 10335977612) (lf 7600896326860307644468) (lf 10335977612) (lf 10335977612)) (node (lf 14161584323) (lf 127558583386144) (lf 14161584323) (lf 14161584323)) (node (lf 1958115) (lf 7674701319752812838968) (lf 1958115) (lf 1958115)) (lf 3424627)) (node (node (lf 7046832169) (lf 9298140897932261146678) (lf 7046832169) (lf 7046832169)) (node (lf 12249124497688531386436) (lf 1044959922079203408) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 9445818463007429755056) (lf 98964972961844))) (node (node (node (lf 1006739467) (lf 119855828107354) (lf 1006739467) (lf 1006739467)) (node (lf 12550824083) (lf 1026933972792016974) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675162) (lf 1153022669609173012) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211529)) (node (node (lf 10182836929063844724740) (lf 819749698234925100) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4228341787) (lf 1022425976594284558) (lf 4228341787) (lf 4228341787)) (node (lf 9003074083391570215076) (lf 990893084097576996) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359055)) (node (node (lf 104463940632718) (lf 8412643138097551884340) (lf 104463940632718) (lf 104463940632718)) (node (lf 5302198343) (lf 124809335062566) (lf 5302198343) (lf 5302198343)) (node (lf 8389500973) (lf 8191237178713918963774) (lf 8389500973) (lf 8389500973)) (lf 3506557)) (node (node (lf 10994520700901422022666) (lf 8855355991966666555450) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 61029271347279) (lf 6051198665889813790732) (lf 61029271347279) (lf 61029271347279)) (lf 16980549813) (lf 100063611633669)))) (node (node (node (node (lf 1204363) (lf 1135009369605242938) (lf 1204363) (lf 1204363)) (node (lf 792728653582860428) (lf 9298185936127558189114) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396576851988690042896) (lf 990899679556829196) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1693419988264484952)) (node (node (lf 112711552868493) (lf 1080990363332509798) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 1144034160576233562) (lf 1499191) (lf 1499191)) (node (lf 17114587355) (lf 999920073622405142) (lf 17114587355) (lf 17114587355)) (lf 3211543)) (node (node (lf 12416393367) (lf 8855419034664868462636) (lf 12416393367) (lf 12416393367)) (node (lf 8523341883) (lf 1022401787874983958) (lf 8523341883) (lf 8523341883)) (node (lf 66527500738601) (lf 1153030367398641702) (lf 66527500738601) (lf 66527500738601)) (lf 3391835)) (node (node (lf 99517413499043) (lf 1080962874669400116) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399367) (lf 1022435875017654328) (lf 14027399367) (lf 14027399367)) (node (lf 17114734831) (lf 999920076843630662) (lf 17114734831) (lf 17114734831)) (lf 981879285827190828))) (node (node (node (lf 319495) (lf 1135019265209892940) (lf 319495) (lf 319495)) (node (lf 1071953479747289230) (lf 8412697194487219961932) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 14698569875) (lf 7969786151448175050766) (lf 14698569875) (lf 14698569875)) (lf 1153060609606910172)) (node (node (lf 3288473613) (lf 138547391594616) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669463) (lf 1144046255204139120) (lf 135802102669463) (lf 135802102669463)) (node (lf 17248788689) (lf 936845484885409824) (lf 17248788689) (lf 17248788689)) (lf 3211559)) (node (node (lf 12550627475) (lf 1144008871808794668) (lf 12550627475) (lf 12550627475)) (node (lf 4228325425) (lf 124809334964250) (lf 4228325425) (lf 4228325425)) (node (lf 892971) (lf 1153029268558086192) (lf 892971) (lf 892971)) (lf 3309929)) (node (node (lf 15503515811) (lf 8412634131997808754742) (lf 15503515811) (lf 15503515811)) (node (lf 13758980291) (lf 124809335308356) (lf 13758980291) (lf 13758980291)) (lf 141303419363537) (lf 837768495663366196))) (node (node (node (lf 1646727) (lf 1135020364721520718) (lf 1646727) (lf 1646727)) (node (lf 3959857203) (lf 9372026965513663807564) (lf 3959857203) (lf 3959857203)) (node (lf 1540295949652901910) (lf 6789140490831622602772) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 17249067249)) (node (node (lf 3422773267) (lf 8412526040109193527340) (lf 3422773267) (lf 3422773267)) (node (lf 8120639529) (lf 1022435872064864268) (lf 8120639529) (lf 8120639529)) (node (lf 1876069) (lf 140750776483872) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 120956615032972) (lf 8855274923874838855732) (lf 120956615032972) (lf 120956615032972)) (node (lf 1613893) (lf 1022418281489170468) (lf 1613893) (lf 1613893)) (node (lf 1859755) (lf 990899682509619256) (lf 1859755) (lf 1859755)) (lf 3408249)) (node (node (lf 12416524455) (lf 9371972910223507357750) (lf 12416524455) (lf 12416524455)) (node (lf 112713566560397) (lf 1022439175700070488) (lf 112713566560397) (lf 112713566560397)) (lf 2007267) (lf 1144013269854748677))) (node (node (node (lf 2885804043) (lf 1144034161046044762) (lf 2885804043) (lf 2885804043)) (node (lf 29140480991253) (lf 9298239990318203011150) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832853197) (lf 140752253517844) (lf 14832853197) (lf 14832853197)) (lf 3326217)) (node (node (lf 1237015) (lf 7600896322462261133356) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078618) (lf 1022439170734014478) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 108203214782563847118798886) (lf 1153029267752779812) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178833)) (node (node (lf 122058542596238) (lf 9371873829932193398836) (lf 122058542596238) (lf 122058542596238)) (node (lf 127007486173379) (lf 140754334040102) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175177933) (lf 990910678028714046) (lf 16175177933) (lf 16175177933)) (lf 3441023)) (node (node (lf 11611234443) (lf 8043708259921224646714) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929465358) (lf 6493947545257412608012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8523817079) (lf 1135007170716205110))))) (node (node (node (node (node (lf 548875) (lf 927843786880041018) (lf 548875) (lf 548875)) (node (lf 12550758539) (lf 9298086856935755857978) (lf 12550758539) (lf 12550758539)) (node (lf 122609439662223) (lf 7969732107153134878732) (lf 122609439662223) (lf 122609439662223)) (lf 1040503)) (node (node (lf 10403045515) (lf 1035953267681312868) (lf 10403045515) (lf 10403045515)) (node (lf 11363446580124630417428) (lf 8486529214475047567450) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 16980353243) (lf 7305703369191469744150) (lf 16980353243) (lf 16980353243)) (lf 3293453)) (node (node (lf 1677910037) (lf 9297996777246626889772) (lf 1677910037) (lf 1677910037)) (node (lf 483373) (lf 1022408384810631188) (lf 483373) (lf 483373)) (node (lf 8781695141208057757862) (lf 1153035864822644772) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375445)) (node (node (lf 3422871587) (lf 9298140896832749518900) (lf 3422871587) (lf 3422871587)) (node (lf 1035941177349128326) (lf 1022425978875985968) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16980484301) (lf 140752253861950) (lf 16980484301) (lf 16980484301)) (lf 125353386082309))) (node (node (node (lf 106501) (lf 1144016568994218042) (lf 106501) (lf 106501)) (node (lf 1062946280693858444) (lf 9371981919621785370682) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178595533) (lf 140752253452300) (lf 132505178595533) (lf 132505178595533)) (lf 1007707)) (node (node (lf 9961593089371192508422) (lf 1135033558256893957) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 31339772698647) (lf 9298240002412830916708) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967070927) (lf 7674638252865355120666) (lf 14967070927) (lf 14967070927)) (lf 3277083)) (node (node (lf 1269787) (lf 8855464070661142249516) (lf 1269787) (lf 1269787)) (node (lf 140200551866551) (lf 1022424877619511318) (lf 140200551866551) (lf 140200551866551)) (node (lf 132506789404901) (lf 8191183127821809025072) (lf 132506789404901) (lf 132506789404901)) (lf 3318163)) (node (node (lf 6641602578041397330052) (lf 9372080995515052818484) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012101) (lf 140749837393976) (lf 15638012101) (lf 15638012101)) (node (lf 1958119) (lf 990910679236673616) (lf 1958119) (lf 1958119)) (lf 1080958476085460999))) (node (node (node (lf 1630343) (lf 981897977524863054) (lf 1630343) (lf 1630343)) (node (lf 7583703085) (lf 8486529206778466173004) (lf 7583703085) (lf 7583703085)) (node (lf 186922882859028) (lf 7674728318260832927758) (lf 186922882859028) (lf 186922882859028)) (lf 14093884496544902398014)) (node (node (lf 9731956877) (lf 139646433427463) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925158) (lf 1022398488668962828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140752388325584) (lf 855785088431357984) (lf 140752388325584) (lf 140752388325584)) (lf 3309875)) (node (node (lf 14698111123) (lf 8043600170231632674868) (lf 14698111123) (lf 14698111123)) (node (lf 401441) (lf 124806918242336) (lf 401441) (lf 401441)) (node (lf 811051) (lf 7969930285327948841008) (lf 811051) (lf 811051)) (lf 3375473)) (node (node (lf 2751782949) (lf 8412643139197063512118) (lf 2751782949) (lf 2751782949)) (node (lf 13893197963) (lf 124809335324742) (lf 13893197963) (lf 13893197963)) (lf 132506789224625) (lf 981883683873701940))) (node (node (node (lf 1253521) (lf 1035947767908483077) (lf 1253521) (lf 1253521)) (node (lf 12550840499) (lf 8486484171881704013902) (lf 12550840499) (lf 12550840499)) (node (lf 8120901657) (lf 7674638249566820237332) (lf 8120901657) (lf 8120901657)) (lf 3227907)) (node (node (lf 10403111059) (lf 6863008545114027376684) (lf 10403111059) (lf 10403111059)) (node (lf 833265998702641304) (lf 1022399588314824718) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 107598382910851810972958756) (lf 17181671456) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3342661)) (node (node (lf 12819062927) (lf 8412634130898297126964) (lf 12819062927) (lf 12819062927)) (node (lf 125907840311491) (lf 1044959919126413348) (lf 125907840311491) (lf 125907840311491)) (node (lf 8389533805) (lf 1153035866164822072) (lf 8389533805) (lf 8389533805)) (lf 3187075)) (node (node (lf 12416589993) (lf 1135007169977974838) (lf 12416589993) (lf 12416589993)) (node (lf 8707854109071898132620) (lf 127558584336488) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023603) (lf 837769590141796359)))) (node (node (node (node (lf 1204357) (lf 981886982408585274) (lf 1204357) (lf 1204357)) (node (lf 3288703013) (lf 8855419042361449857082) (lf 3288703013) (lf 3288703013)) (node (lf 8781650092566125297806) (lf 7010555458514021908492) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 974903)) (node (node (lf 9887797105876965343236) (lf 125353252028516) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134702322458773) (lf 1035947769116541018) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980353229) (lf 1153018271696814102) (lf 16980353229) (lf 16980353229)) (lf 3244303)) (node (node (lf 2214797333) (lf 8855355984270085161004) (lf 2214797333) (lf 2214797333)) (node (lf 8389091373) (lf 1022425976996937748) (lf 8389091373) (lf 8389091373)) (node (lf 62129454243941) (lf 140752253648932) (lf 62129454243941) (lf 62129454243941)) (lf 3490133)) (node (node (lf 1351717) (lf 1026919679140855860) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 124809335144496) (lf 5436416069) (lf 5436416069)) (node (lf 7584211047) (lf 990910678431367236) (lf 7584211047) (lf 7584211047)) (lf 819749699107340332))) (node (node (node (lf 1155205) (lf 1026932874152804428) (lf 1155205) (lf 1155205)) (node (lf 11879637135) (lf 1135009369001230394) (lf 11879637135) (lf 11879637135)) (node (lf 132505178579145) (lf 936826793187606542) (lf 132505178579145) (lf 132505178579145)) (lf 2056411)) (node (node (lf 1695887) (lf 1144040758250029158) (lf 1695887) (lf 1695887)) (node (lf 93696104730989123407855654) (lf 9372081021903331885156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967087313) (lf 1153030366593335322) (lf 14967087313) (lf 14967087313)) (lf 3277089)) (node (node (lf 1270064574753816586) (lf 8855473077860397006892) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1564855) (lf 1022439171270885398) (lf 1564855) (lf 1564855)) (node (lf 8855486620552901755048) (lf 7674701315354766327856) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424613)) (node (node (lf 1368103) (lf 8412553067204515938358) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 1022435875420307518) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1974385) (lf 1153043564356943952) (lf 1974385) (lf 1974385)) (lf 94567060668460))) (node (node (node (lf 335889) (lf 1035941172919189582) (lf 335889) (lf 335889)) (node (lf 16174686381) (lf 9371972922318135263308) (lf 16174686381) (lf 16174686381)) (node (lf 6376071191) (lf 1153040261392826382) (lf 6376071191) (lf 6376071191)) (lf 9445881521099734106334)) (node (node (lf 14026940557) (lf 1144052852273938439) (lf 14026940557) (lf 14026940557)) (node (lf 1515577) (lf 1022408384273760268) (lf 1515577) (lf 1515577)) (node (lf 827491) (lf 140749836845088) (lf 827491) (lf 827491)) (lf 3424567)) (node (node (lf 14832328853) (lf 9297978767246163886132) (lf 14832328853) (lf 14832328853)) (node (lf 11880144576919061954627) (lf 124808529051680) (lf 11880144576919061954627) (lf 11880144576919061954627)) (node (lf 1941731) (lf 1153040263674527792) (lf 1941731) (lf 1941731)) (lf 3482023)) (node (node (lf 3825541157) (lf 8486484158687564480566) (lf 3825541157) (lf 3825541157)) (node (lf 44535388921925) (lf 140754334302278) (lf 44535388921925) (lf 44535388921925)) (lf 8892402629997261095088) (lf 1035926879402246196))) (node (node (node (lf 1646745) (lf 1080983766396960858) (lf 1646745) (lf 1646745)) (node (lf 12282388643) (lf 9371927887421373104206) (lf 12282388643) (lf 12282388643)) (node (lf 1558312547386998810) (lf 7231952420594004721684) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 8412535047308448284716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717040758936) (lf 1022413881966198798) (lf 101717040758936) (lf 101717040758936)) (node (lf 9003074085041039229124) (lf 7231952429390097743908) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3440973)) (node (node (lf 14966513807) (lf 9298077846437966217268) (lf 14966513807) (lf 14966513807)) (node (lf 1026932878448541828) (lf 1022424878693253158) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693645) (lf 999920075904106552) (lf 7315693645) (lf 7315693645)) (lf 3416479)) (node (node (lf 3020251171) (lf 8043699252721969889338) (lf 3020251171) (lf 3020251171)) (node (lf 44535523139599) (lf 140752723886174) (lf 44535523139599) (lf 44535523139599)) (lf 1728691) (lf 1026920779659116598)))) (node (node (node (node (lf 1204359) (lf 1080966174210916410) (lf 1204359) (lf 1204359)) (node (lf 97318390292621) (lf 8486529196882861523002) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843434573) (lf 7231952416195958210572) (lf 62127843434573) (lf 62127843434573)) (lf 66528440295513)) (node (node (lf 11610988683) (lf 1144039658604183652) (lf 11610988683) (lf 11610988683)) (node (lf 9002839869819446395028) (lf 9298239996915272777818) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364451407) (lf 1153025968278323222) (lf 69825364451407) (lf 69825364451407)) (lf 3277077)) (node (node (lf 5972959257) (lf 8043708252224643252268) (lf 5972959257) (lf 5972959257)) (node (lf 8389042221) (lf 1022439171136667668) (lf 8389042221) (lf 8389042221)) (node (lf 66528037642341) (lf 8560081975002093977638) (lf 66528037642341) (lf 66528037642341)) (lf 3424599)) (node (node (lf 88253503491431971867082756) (lf 1035926878395613236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047094345) (lf 1022421581366280248) (lf 7047094345) (lf 7047094345)) (node (lf 7449927759) (lf 1153043563551637572) (lf 7449927759) (lf 7449927759)) (lf 927836090164428844))) (node (node (node (lf 1105927) (lf 112158239719429) (lf 1105927) (lf 1105927)) (node (lf 12819161231) (lf 8486430127586663841868) (lf 12819161231) (lf 12819161231)) (node (lf 16174948497) (lf 7231916388498450808846) (lf 16174948497) (lf 16174948497)) (lf 9445872513900345131228)) (node (node (lf 3288473615) (lf 1144046255204073479) (lf 3288473615) (lf 3288473615)) (node (lf 105015777091735) (lf 1144040757646000230) (lf 105015777091735) (lf 105015777091735)) (node (lf 17248805073) (lf 855780690384781344) (lf 17248805073) (lf 17248805073)) (lf 3260709)) (node (node (lf 1269899) (lf 9298239971626505338924) (lf 1269899) (lf 1269899)) (node (lf 516153) (lf 1022408385213284378) (lf 516153) (lf 516153)) (node (lf 909421) (lf 7674728336952530599984) (lf 909421) (lf 909421)) (lf 3408231)) (node (node (lf 10847144912192706764806) (lf 9297996782744185028662) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6107553867) (lf 1022425980218163268) (lf 6107553867) (lf 6107553867)) (node (lf 13577312605488510992464) (lf 140752388325470) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1144008872412823596))) (node (node (node (lf 1187975) (lf 113257751363589) (lf 1187975) (lf 1187975)) (node (lf 1080961228892078224) (lf 9371981929517390020684) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 7986733079) (lf 792714901499150356) (lf 7986733079) (lf 7986733079)) (lf 9408965512754617893054)) (node (node (lf 1543675923) (lf 7527082324569524437036) (lf 1543675923) (lf 1543675923)) (node (lf 3825655849) (lf 1022424876948422668) (lf 3825655849) (lf 3825655849)) (node (lf 1892579) (lf 140750239547424) (lf 1892579) (lf 1892579)) (lf 3522875)) (node (node (lf 120956615032972) (lf 8043618184630142189620) (lf 120956615032972) (lf 120956615032972)) (node (lf 13624729795) (lf 17181728800) (lf 13624729795) (lf 13624729795)) (node (lf 1958091) (lf 7969849224932702535736) (lf 1958091) (lf 1958091)) (lf 3473779)) (node (node (lf 7046897705) (lf 9371927874227233570870) (lf 7046897705) (lf 7046897705)) (node (lf 100344827885064449117683724) (lf 140751447810128) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1666398940256026674) (lf 98965107179572))) (node (node (node (lf 1812045835) (lf 1135026961791287386) (lf 1812045835) (lf 1812045835)) (node (lf 1482805) (lf 9298185947122674466894) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029609626) (lf 8191210134026410508308) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227913)) (node (node (lf 12147925139) (lf 9297978762848117375020) (lf 12147925139) (lf 12147925139)) (node (lf 3959775259) (lf 1022431474152505358) (lf 3959775259) (lf 3959775259)) (node (lf 1892455) (lf 1153025969217847332) (lf 1892455) (lf 1892455)) (lf 3408207)) (node (node (lf 122056126677134) (lf 8855364995867386429492) (lf 122056126677134) (lf 122056126677134)) (node (lf 56630151028807) (lf 1022439172344627238) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315497005) (lf 1153029269497610302) (lf 7315497005) (lf 7315497005)) (lf 3359103)) (node (node (lf 1417387) (lf 918836586618650682) (lf 1417387) (lf 1417387)) (node (lf 52232238784527) (lf 6789068428839538032652) (lf 52232238784527) (lf 52232238784527)) (lf 16443547829) (lf 100064484589622)))) (node (node (node (node (lf 1335435) (lf 1135009369739460666) (lf 1335435) (lf 1335435)) (node (lf 1062946280693907620) (lf 9371972912422530613306) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901283135817486237712) (lf 8560172032700990390284) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1693419988264484920)) (node (node (lf 13758734477) (lf 1080990363466727526) (lf 13758734477) (lf 13758734477)) (node (lf 31339772796967) (lf 9372081016405773746266) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827035) (lf 140752253534230) (lf 1827035) (lf 1827035)) (lf 3227927)) (node (node (lf 14563877015) (lf 981879284820557868) (lf 14563877015) (lf 14563877015)) (node (lf 8523341879) (lf 124804636344342) (lf 8523341879) (lf 8523341879)) (node (lf 66528037642313) (lf 1153035864956862502) (lf 66528037642313) (lf 66528037642313)) (lf 3440987)) (node (node (lf 125905692565667) (lf 9298239976024551850036) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270279) (lf 124809335210040) (lf 14564270279) (lf 14564270279)) (node (lf 16175194319) (lf 1044956073117417542) (lf 16175194319) (lf 16175194319)) (lf 1026915281966759980))) (node (node (node (lf 581639) (lf 1135019265344110668) (lf 581639) (lf 581639)) (node (lf 1071961176731369614) (lf 8855419052257054507084) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 119860928987282) (lf 8191147080333092323342) (lf 119860928987282) (lf 119860928987282)) (lf 1139548161054703836)) (node (node (lf 5435957261) (lf 138546787581959) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841239) (lf 9372081028500401651824) (lf 105015642841239) (lf 105015642841239)) (node (lf 17248755921) (lf 972874282441244704) (lf 17248755921) (lf 17248755921)) (lf 3260711)) (node (node (lf 14698111123) (lf 9372080991117006307372) (lf 14698111123) (lf 14698111123)) (node (lf 4228325409) (lf 1044959918455324698) (lf 4228325409) (lf 4228325409)) (node (lf 909411) (lf 7674737344151785357360) (lf 909411) (lf 909411)) (lf 3359083)) (node (node (lf 127005875298467) (lf 918834387595395126) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698520779) (lf 1022439174357893188) (lf 14698520779) (lf 14698520779)) (lf 141303419363505) (lf 837768495797583924))) (node (node (node (lf 1187973) (lf 1135020364855738446) (lf 1187973) (lf 1187973)) (node (lf 3557187619) (lf 1135019264605880396) (lf 3557187619) (lf 3557187619)) (node (lf 1540295950055555094) (lf 7231862348601457147924) (lf 1540295950055555094) (lf 1540295950055555094)) (lf 17249050865)) (node (node (lf 10134659219) (lf 8855247897879028072492) (lf 10134659219) (lf 10134659219)) (node (lf 8120639513) (lf 1022439170599796748) (lf 8120639513) (lf 8120639513)) (node (lf 59930430971941) (lf 140751447654432) (lf 59930430971941) (lf 59930430971941)) (lf 3359043)) (node (node (lf 14765162636) (lf 837768494790950964) (lf 14765162636) (lf 14765162636)) (node (lf 6778626117) (lf 1022421580024102948) (lf 6778626117) (lf 6778626117)) (node (lf 1663147) (lf 1153029269094957112) (lf 1663147) (lf 1663147)) (lf 3424633)) (node (node (lf 15637749927) (lf 8855473083357955145782) (lf 15637749927) (lf 15637749927)) (node (lf 121509793800333) (lf 1044959922616074328) (lf 121509793800333) (lf 121509793800333)) (lf 2007251) (lf 1144013270325116980))) (node (node (node (lf 9597722763) (lf 1144034160575987719) (lf 9597722763) (lf 9597722763)) (node (lf 3825639461) (lf 9372026966613175435342) (lf 3825639461) (lf 3825639461)) (node (lf 16980353243) (lf 792716001010778134) (lf 16980353243) (lf 16980353243)) (lf 3178765)) (node (node (lf 10256632912558071889926) (lf 8043618180232095678508) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1126004372998013082) (lf 1044959917650018318) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 108203214782563297027211302) (lf 1153030367264423972) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211601)) (node (node (lf 999903581216882830) (lf 8412697181293080428596) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 927851487757353094) (lf 1022418282294476848) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16175177901) (lf 8191327250706466537534) (lf 16175177901) (lf 16175177901)) (lf 3473791)) (node (node (lf 1400995) (lf 8412643141396086767674) (lf 1400995) (lf 1400995)) (node (lf 100949364644899552838074382) (lf 792710503452639244) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8121147495) (lf 1144014369836744758))))) (node (node (node (node (node (lf 548899) (lf 981886979388424197) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 9371873833230728282170) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 990882087370522636) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8523800631)) (node (node (lf 7453250302387237781643) (lf 1080989263820882020) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740181) (lf 8855464095949909688410) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980353229) (lf 7674638250666331865110) (lf 16980353229) (lf 16980353229)) (lf 3326221)) (node (node (lf 2214797335) (lf 9371783753541599313964) (lf 2214797335) (lf 2214797335)) (node (lf 1024059) (lf 1022413882368851988) (lf 1024059) (lf 1024059)) (node (lf 9076843046387410583718) (lf 990910676283883556) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391829)) (node (node (lf 11208532131) (lf 9371927873127721943092) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 1022431476434206768) (lf 1646665) (lf 1646665)) (node (lf 16980484269) (lf 7674737355146901635140) (lf 16980484269) (lf 16980484269)) (lf 126452897726469))) (node (node (node (lf 172037) (lf 927853682350473292) (lf 172037) (lf 172037)) (node (lf 12819243179) (lf 1080966173204283450) (lf 12819243179) (lf 12819243179)) (node (lf 14027448521) (lf 1153043559793541132) (lf 14027448521) (lf 14027448521)) (lf 1007675)) (node (node (lf 1216014781417381894) (lf 1135033558861054054) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 65424767508519) (lf 9372026978707803340900) (lf 65424767508519) (lf 65424767508519)) (node (lf 17114587355) (lf 7969786158045244817434) (lf 17114587355) (lf 17114587355)) (lf 3178785)) (node (node (lf 50031738707987) (lf 1026915281094344748) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564859) (lf 1022425977131155478) (lf 1564859) (lf 1564859)) (node (lf 132506789404841) (lf 8560118009296671146032) (lf 132506789404841) (lf 132506789404841)) (lf 3514795)) (node (node (lf 8412490009117514285188) (lf 7527109351664846848054) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564335817) (lf 1022424880303865918) (lf 14564335817) (lf 14564335817)) (node (lf 17114718415) (lf 1153040265822011472) (lf 17114718415) (lf 17114718415)) (lf 1080958477629521964))) (node (node (node (lf 139271) (lf 1026933973664432206) (lf 139271) (lf 139271)) (node (lf 7583703057) (lf 8855464088253328293964) (lf 7583703057) (lf 7583703057)) (node (lf 22817570836) (lf 8191237152325639897102) (lf 22817570836) (lf 22817570836)) (lf 14093884496544365527102)) (node (node (lf 11879456911) (lf 139647037456504) (lf 11879456911) (lf 11879456911)) (node (lf 9076653869361651925142) (lf 1022399588180606988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140752388292816) (lf 936849882931986464) (lf 140752388292816) (lf 140752388292816)) (lf 3424565)) (node (node (lf 14698111115) (lf 8412535051706494795828) (lf 14698111115) (lf 14698111115)) (node (lf 3825606689) (lf 124807320944672) (lf 3825606689) (lf 3825606689)) (node (lf 614443) (lf 8191291214212866113584) (lf 614443) (lf 614443)) (lf 3408241)) (node (node (lf 3288670247) (lf 927841586850152502) (lf 3288670247) (lf 3288670247)) (node (lf 14698504387) (lf 1022439174492110918) (lf 14698504387) (lf 14698504387)) (lf 141303419117745) (lf 1026919680013271092))) (node (node (node (lf 1384593) (lf 1035947769988956250) (lf 1384593) (lf 1384593)) (node (lf 12148170915) (lf 8855419053356566134862) (lf 12148170915) (lf 12148170915)) (node (lf 14564262040) (lf 7969786154746709934100) (lf 14564262040) (lf 14564262040)) (lf 3260675)) (node (node (lf 14161207443) (lf 7527091331768779194412) (lf 14161207443) (lf 14161207443)) (node (lf 101717040857256) (lf 124804099473422) (lf 101717040857256) (lf 101717040857256)) (node (lf 13134550210374361710628) (lf 140753058463776) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3227975)) (node (node (lf 14966546575) (lf 8486421107193269551156) (lf 14966546575) (lf 14966546575)) (node (lf 918844288368394372) (lf 140752723410980) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584194637) (lf 990910677626060856) (lf 7584194637) (lf 7584194637)) (lf 3219847)) (node (node (lf 15637815465) (lf 1144014369366933558) (lf 15637815465) (lf 15637815465)) (node (lf 8707854107422429315212) (lf 17181671523) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056419) (lf 837769595309211702)))) (node (node (node (node (lf 1335429) (lf 1026922978548154426) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 981886981401952314) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125265038) (lf 7674638245168773726220) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114783975)) (node (node (lf 81000834017446539126980612) (lf 125353386246244) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 828761849185206420) (lf 9298194960918998990938) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1826911) (lf 7305739397988488773654) (lf 1826911) (lf 1826911)) (lf 3260687)) (node (node (lf 3825410069) (lf 918828890037256236) (lf 3825410069) (lf 3825410069)) (node (lf 434221) (lf 1022431474555158548) (lf 434221) (lf 434221)) (node (lf 66527500755045) (lf 1153049058962374692) (lf 66527500755045) (lf 66527500755045)) (lf 3539285)) (node (node (lf 55528894275619) (lf 9298185932829023305780) (lf 55528894275619) (lf 55528894275619)) (node (lf 5973286981) (lf 140749300326448) (lf 5973286981) (lf 5973286981)) (node (lf 8523751535) (lf 8560262135479863541828) (lf 8523751535) (lf 8523751535)) (lf 819749699241558060))) (node (node (node (lf 1220741) (lf 1035940071326973957) (lf 1220741) (lf 1220741)) (node (lf 16040468647) (lf 1144016568390189114) (lf 16040468647) (lf 16040468647)) (node (lf 16174948557) (lf 140747018076174) (lf 16174948557) (lf 16174948557)) (lf 2056379)) (node (node (lf 1187857) (lf 1135039056419192944) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 9298240003512342544486) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17248805085) (lf 1153035864151556122) (lf 17248805085) (lf 17248805085)) (lf 3326241)) (node (node (lf 1270064576834265106) (lf 9298194935630231552044) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 17114325175) (lf 1044959918186889238) (lf 17114325175) (lf 17114325175)) (node (lf 1049465172316979368) (lf 7969849220534656024624) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457381)) (node (node (lf 10846928731713944436742) (lf 8486340043499488362550) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1663051) (lf 1044959920871243838) (lf 1663051) (lf 1663051)) (node (lf 62129856913489) (lf 1153049061915164752) (lf 62129856913489) (lf 62129856913489)) (lf 1135001673023848492))) (node (node (node (lf 598033) (lf 1035941173053407310) (lf 598033) (lf 598033)) (node (lf 16174686377) (lf 8855473095452583051340) (lf 16174686377) (lf 16174686377)) (node (lf 5973270551) (lf 1153043559927758862) (lf 5973270551) (lf 5973270551)) (lf 9445881521099734106302)) (node (node (lf 14027202705) (lf 1144052852877934716) (lf 14027202705) (lf 14027202705)) (node (lf 3825655861) (lf 1022413881831981068) (lf 3825655861) (lf 3825655861)) (node (lf 843875) (lf 936853181466918944) (lf 843875) (lf 843875)) (lf 3178809)) (node (node (lf 14832328845) (lf 9371765743541136310324) (lf 14832328845) (lf 14832328845)) (node (lf 13356277955) (lf 124809065988128) (lf 13356277955) (lf 13356277955)) (node (lf 1941707) (lf 140752253747248) (lf 1941707) (lf 1941707)) (lf 3359091)) (node (node (lf 7046766629) (lf 8855419040162426601526) (lf 7046766629) (lf 7046766629)) (node (lf 59928820162629) (lf 1022435876628267088) (lf 59928820162629) (lf 59928820162629)) (lf 9445818464107209818288) (lf 1080962875676033076))) (node (node (node (lf 1646761) (lf 119854821228549) (lf 1646761) (lf 1646761)) (node (lf 12282388627) (lf 8486529207877977800782) (lf 12282388627) (lf 12282388627)) (node (lf 12765696389844702937114) (lf 7674674278363839266836) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3383707)) (node (node (lf 1220629) (lf 8486322023603420708908) (lf 1220629) (lf 1220629)) (node (lf 101716906541208) (lf 1022418280012775438) (lf 101716906541208) (lf 101716906541208)) (node (lf 9003074085041039229092) (lf 7674674287159932289060) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457357)) (node (node (lf 14966841495) (lf 9371864822732938641460) (lf 14966841495) (lf 14966841495)) (node (lf 1026932878649892996) (lf 1022425978204897318) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7315693613) (lf 140752253812792) (lf 7315693613) (lf 7315693613)) (lf 3441021)) (node (node (lf 3959791659) (lf 8412634134196832010298) (lf 3959791659) (lf 3959791659)) (node (lf 52232238784583) (lf 140753059471464) (lf 52232238784583) (lf 52232238784583)) (lf 9224480056518695862450) (lf 1035927978913873974)))) (node (node (node (node (lf 1335431) (lf 102262634921989) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 8855464078357723643962) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434513) (lf 1153022669072302092) (lf 62127843434513) (lf 62127843434513)) (lf 66528440295481)) (node (node (lf 13758472331) (lf 1144039658738401380) (lf 13758472331) (lf 13758472331)) (node (lf 1098977826827436180) (lf 9372026973210245202010) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8523604047) (lf 1153030366324899862) (lf 8523604047) (lf 8523604047)) (lf 3293461)) (node (node (lf 5973155865) (lf 9298086849239174463532) (lf 5973155865) (lf 5973155865)) (node (lf 1564735) (lf 1044959918052671508) (lf 1564735) (lf 1564735)) (node (lf 62129454227497) (lf 8560118003799113007142) (lf 62129454227497) (lf 62129454227497)) (lf 3473751)) (node (node (lf 88255274378863047984037892) (lf 9298194940028278063156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047159881) (lf 1022424879901212728) (lf 7047159881) (lf 7047159881)) (node (lf 8523735119) (lf 990906280519008326) (lf 8523735119) (lf 8523735119)) (lf 927836090298646572))) (node (node (node (lf 122887) (lf 112159112495180) (lf 122887) (lf 122887)) (node (lf 855780697633505422) (lf 9298086866831360507980) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8855378520966094717072) (lf 7305703364793423233038) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1153060609606975724)) (node (node (lf 5435957263) (lf 1144046255808168048) (lf 5435957263) (lf 5435957263)) (node (lf 135802505339063) (lf 9372081023002843512934) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832836817) (lf 882802288551657504) (lf 14832836817) (lf 14832836817)) (lf 3309861)) (node (node (lf 1532059) (lf 9372026947921477763116) (lf 1532059) (lf 1532059)) (node (lf 516145) (lf 1022418280818081818) (lf 516145) (lf 516145)) (node (lf 893027) (lf 7969876242132420296752) (lf 893027) (lf 893027)) (lf 3424615)) (node (node (lf 127005875314855) (lf 9371783759039157452854) (lf 127005875314855) (lf 127005875314855)) (node (lf 6107521091) (lf 1022431477776384068) (lf 6107521091) (lf 6107521091)) (node (lf 13577312605488510992432) (lf 140753059414120) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 819754097153851444))) (node (node (node (lf 1253511) (lf 113258624122958) (lf 1253511) (lf 1253511)) (node (lf 1466419) (lf 1080976068808933452) (lf 1466419) (lf 1466419)) (node (lf 1540295950055702598) (lf 972858889278324756) (lf 1540295950055702598) (lf 1540295950055702598)) (lf 141304359002353)) (node (node (lf 1812111379) (lf 7600869300864496861228) (lf 1812111379) (lf 1812111379)) (node (lf 8120639543) (lf 1022425976460066828) (lf 8120639543) (lf 8120639543)) (node (lf 1859779) (lf 120959432949792) (lf 1859779) (lf 1859779)) (lf 3350935)) (node (node (lf 14765211796) (lf 8412553066105004310580) (lf 14765211796) (lf 14765211796)) (node (lf 14161600707) (lf 17181925408) (lf 14161600707) (lf 14161600707)) (node (lf 1958059) (lf 8191210153817619808312) (lf 1958059) (lf 1958059)) (lf 3252619)) (node (node (lf 11342766245) (lf 8486529194683838267446) (lf 11342766245) (lf 11342766245)) (node (lf 12249124497688531386380) (lf 140752723771472) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2023669) (lf 1135006071070359604))) (node (node (node (lf 2885787659) (lf 1135026961925505114) (lf 2885787659) (lf 2885787659)) (node (lf 31339638579237) (lf 9371981930616901648462) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224362949183415074970) (lf 1153025968144105492) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260681)) (node (node (lf 12147957909) (lf 9371765739143089799212) (lf 12147957909) (lf 12147957909)) (node (lf 94905178124557991190806554) (lf 1022435872199081998) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 57731273252903) (lf 990899681167441956) (lf 57731273252903) (lf 57731273252903)) (lf 3457359)) (node (node (lf 122058542629014) (lf 927840487338524724) (lf 122058542629014) (lf 122058542629014)) (node (lf 6912860231) (lf 1044959919260631078) (lf 6912860231) (lf 6912860231)) (node (lf 16175177957) (lf 1153030369009254462) (lf 16175177957) (lf 16175177957)) (lf 3383707)) (node (node (lf 11611234467) (lf 9298077849736501100602) (lf 11611234467) (lf 11611234467)) (node (lf 52232104501263) (lf 990873291277369356) (lf 52232104501263) (lf 52232104501263)) (lf 138554908639412) (lf 100064618807350)))) (node (node (node (node (lf 1335443) (lf 1144016568389681157) (lf 1335443) (lf 1335443)) (node (lf 8707655931444491223180) (lf 8855473085556978401338) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716465226540187664) (lf 1153030365653811212) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1693419988264353848)) (node (node (lf 7527046280383705464964) (lf 126451891093509) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339772796951) (lf 1035953266674679908) (lf 31339772796951) (lf 31339772796951)) (node (lf 17114587343) (lf 1153049058022850582) (lf 17114587343) (lf 17114587343)) (lf 3277079)) (node (node (lf 12416393365) (lf 9298140892434703007788) (lf 12416393365) (lf 12416393365)) (node (lf 69823216705591) (lf 1022407285433204758) (lf 69823216705591) (lf 69823216705591)) (node (lf 66528037642281) (lf 7010591507102250238000) (lf 66528037642281) (lf 66528037642281)) (lf 3473755)) (node (node (lf 125906229436579) (lf 9372026952319524274228) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012103) (lf 1044959920468590648) (lf 15638012103) (lf 15638012103)) (node (lf 1974511) (lf 140752253927494) (lf 1974511) (lf 1974511)) (lf 1035922479140667397))) (node (node (node (lf 1171591) (lf 1144026464464650316) (lf 1171591) (lf 1171591)) (node (lf 1071961176731336846) (lf 981896877006602316) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 5973254165) (lf 1153018271159943182) (lf 5973254165) (lf 5973254165)) (lf 2089087)) (node (node (lf 3288604689) (lf 138547525812344) (lf 3288604689) (lf 3288604689)) (node (lf 105015642742935) (lf 1144052852273938552) (lf 105015642742935) (lf 105015642742935)) (node (lf 1153043565163249872) (lf 120958090608672) (lf 1153043565163249872) (lf 1153043565163249872)) (lf 3309863)) (node (node (lf 12550627467) (lf 6863008549512073887796) (lf 12550627467) (lf 12550627467)) (node (lf 4228259873) (lf 124805575901216) (lf 4228259873) (lf 4228259873)) (node (lf 909387) (lf 7969885249331675054128) (lf 909387) (lf 909387)) (lf 3391851)) (node (node (lf 15503646887) (lf 9298077847537477845046) (lf 15503646887) (lf 15503646887)) (node (lf 13758980235) (lf 1044959921273897028) (lf 13758980235) (lf 13758980235)) (lf 141303419347121) (lf 927840488210939956))) (node (node (node (lf 1253509) (lf 1144027563976278094) (lf 1253509) (lf 1253509)) (node (lf 3959873587) (lf 1144026463994839116) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 7674584206371291693076) (lf 1777753) (lf 1777753)) (lf 141304291885296)) (node (node (lf 10403094675) (lf 810742498980167724) (lf 10403094675) (lf 10403094675)) (node (lf 94300641405253634983526424) (lf 1044959917515800588) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 57731139018789) (lf 120960775290912) (lf 57731139018789) (lf 57731139018789)) (lf 3490115)) (node (node (lf 10403111055) (lf 9297996781644673400884) (lf 10403111055) (lf 10403111055)) (node (lf 97926681079912863791333380) (lf 1022424878559035428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9224444023323630321834) (lf 7969885253729721565240) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3449251)) (node (node (lf 11879653541) (lf 9298194941127789690934) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898132676) (lf 140752723837016) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007219) (lf 1144013269854748679))) (node (node (node (lf 10403029131) (lf 1144034161180262490) (lf 10403029131) (lf 10403029131)) (node (lf 3825639445) (lf 1135020364117508174) (lf 3825639445) (lf 3825639445)) (node (lf 1810651) (lf 972859988789952534) (lf 1810651) (lf 1810651)) (lf 3195149)) (node (node (lf 12282175639) (lf 8412553061706957799468) (lf 12282175639) (lf 12282175639)) (node (lf 1126002723126591642) (lf 140752723230734) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 128108608413863) (lf 7969930278730879074340) (lf 128108608413863) (lf 128108608413863)) (lf 3244369)) (node (node (lf 158331889188880) (lf 8486484157588052852788) (lf 158331889188880) (lf 158331889188880)) (node (lf 8486430125394151096454) (lf 828759096714264624) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980484325) (lf 8560262132181328658494) (lf 16980484325) (lf 16980484325)) (lf 3506559)) (node (node (lf 1532075) (lf 8486430117691059191866) (lf 1532075) (lf 1532075)) (node (lf 122609573945547) (lf 936825693675978764) (lf 122609573945547) (lf 122609573945547)) (lf 991351) (lf 1144014369970962486))))))
set_option maxRecDepth 524288 in
private def p24603 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37da6f8c1d71be1070602181c0870301141c04385808a0e121bfc04506fd0df6022837c870701141c146518c561942327c62b0c9d194e31586528c9b18ac32646558c5619526ddc62b1b75069e01881a688eb18b423a44738c5a11ca180c62f060111e6316847888e318b423844778c5a11da31cc6290c71062e26c818a8a13135428441038082040a04fc02d013d03e601780f889df134c277450789aa141a282c4d50a09140e26a85028a03135428041a5806206920d5c031035506a601881a886d300cc1b4436780660d9a1b6c03306d90dae019836a86df00cc1b742f98c5e0be217dc62f05f50bf631782fc89e3134c27844f389a613ca31ec6290c7918ee314863a8c6f18a431b46358c5218d2767c6211d9d3b2e0188eca9d8315f47604c0b8422083460546618cc2002276ac38109ae0d5c2f74ed38ab615640438e1e9da305740ab807f013d370e2c984fa8df3188c2cb83fb0c92370c37c4ecf8c4a188c54e4ecd899a133c5504ecb80b2005c0d44ec99b8a1ca2763c31d0f193b161da8dc69d871674214840e88d7124c23546f78e9a1bda760c02d006209340fa821e9d7f096416782ac9d7b07145bb4229845208c4180467f80a219fc0494ebb8b3a10a42e44eb98b36193a75bc5990a051cbe3a6872e9d6b128426340a7806e029a759c59309f119d63ab867500a13ac6381817f0dae1aba757c41f1d333a640284e9b80a23a6c0ca4ead8e5a1d7c3b746998eca1a62154c2a90ea31db43a885d48d5705fc355869c8d271d9c3494eab91c60c2c483467f979a19ca097c12f0cfd10d621a80709d5300fc021823a9d4f096c12f894c9d4b0abc3bd86cd8ebe1b323a9c75f0ea61752751c6a70d131d9434446ab8eae1aaa750c493092e29aa74fc31b063a26d238bc60908ae1c5c27c4bf18dfa2f363b3867e96f72fc45bd84f717993a76188830712ad3a6e35886729d3319d43ab86fe9d2f094c0384e95807e0902359c7570d653a4e44a889700e13a4606480709d1f048c0384e8d8b3e08f271fce3f1b8d39e6316847508e6155473c4e739ce611dc2af843b087207ec745c1f700453a2609b8dcc84e709cc1388e288e7b18ac2d4873c9d0f189c18f8e409cff39fc742ce6f12b91c563af87149cff0c1c73f89a08dab1b6c36a4e838b1e3a062498e488e731d3439c4e7f8b0e0c1446f4e7d8b6e39ee12182389cf3178c32a4e77860e2682379c7770de539d630185930c8139ce2ac85e908ed39c61bb84f89cdf04dc0ff8e6d8c5e0c9c17e4e6b8a5639a60f282ee9ccf10942054e2b87720f7a6dfc3a500e10bfe317820505fe370413882731c551a8e3b286a28cef19dc02842058c5e157410182051b7d13fe27f852e9ccb15ec2e447418b1e19022a4c7410a91398e2cd864c9cc3167c11c4e5f88fa18e42ee84709cbb0c9c3b5c62f08fe050c23a84730aba17b418046698cd21daa72dc4150b7139660ff855e9caf049471ec62f03fe38f272ac3b31b8d394e056840c9ca318c432f4e4f826e38ea726c589013a08826ffc62f03fe0ca42d48dfe8e331ddc38c4e4b8c4a11aa724c6050c81191e31186469c8f165c3234e458b36194a721c59d1bd9390630386449c7f14e43194e3d86560c042f283c49c0f18bc1358e069c7718bc135832305f538e6317832b0ca938de3178327060137fe32a85e51bfd0f16317832b0b5219521e0c3c50782008a71ac6230c661dd4321c6230c06164c32144fd899e13f2719c3b91c291cf6194864e8e430cbc327466f8cde1cf42a4466b8cd61c82718c5711c5f125431186330ed219bc38c84689c5b1db438d4e2b87920f1c0114e29877e0eec0114e278c82376e6ed871a9c4b09142db4e238a1a13ea710c7370ef5387e26b84d90045387630284970c811bbe3a686ee9c37121c2c2863a9c3316dc3b5876d0e8d385e6e287449c2b16246f64e138b1e384631186429c1f09142dc4e0d8c5e0c9c0ff8dfe9c17134c2f8857f09dd37ee26985831bd91dd66fd87748e6f1d7c39b42e985d2152238bc7390e9a1c5a704c5490e3e1d343a04e0786460be2702c09d0445190631186409c07104c2da4e0182460bba6ffc137060137f638c8dfb8eee1da26fcc0dd01f119de3a1867685cb0d3c1bf42998062075c0c381a8851f0ad41724131851e177c14c412f8ece1aa2071c131000204ba070c0e301c217ba6fbc26505f137d613182c69b7b184c6de4df3805e047c0384df1830e069a6f7c1d903ae08726f6c62f03f2157a6f3c1f51bcd37ae02181db00e137a60fa8589077a157a6f3c5a504753796022839f00e11ac63b386b09bc7075c02181870381378621580709bbf07e4111814f05fd3776314857f0be218da6ebc62d0932375a0a3c5ab082105160a2814700453756311825f0c0e0bdc6ea86429bb719a43bc4dd9815a08f26e9c4cd0ade374a276c4d309d91b6631186d888d3188c1da84688db3190429f84688cdb19b436c4dd7878611c26eac7790da31db43684dd3832613a26e8c3a50a61373e31187190e3619bc33487690ef218cc29a86409b9b07e417e4dcb8a16187239fc5490ef20ba63b6873e85cf0ba403582e69b930b6430f4dc78c4a11a26e2c7770ee9370e335877e9b8311dc2f682fe9b7f11dc21c843b004536f626a85a5037e14226ddc6110ca914ae032806b04a914a6294806f0a55) (q (ReplayFast.packedGroup 6 0x16ac7ac4fd58b4a08e21f4cfd50ccd0f861f4854f07c109c60608eb10835080e13882031c6d3f5e27b81b09fab1a6407e4fd38aa215741f24fd1851203e2207c5f509e51026204840e9f9f168432a4f3580de3e2a241c4831e693f361cf83829f97152c2aa83e48ca70ccc3294f598b123d62770c3331dc138662b28e189f93184c2d281bf0a053f1e2a7855d04393f162c38fc38be618f27d6c0c51f5903a607485ee800303cc000808a85630aec15885ee8d0b1adc3424fc18d661a040454fbf89d60daa34bc6b70d2d3ef60398fbc8d172f343454fbd814a1a2c5e6808c9f7717ac2f082c89f730f0c25284789f6f077c0d44e199c3218ca6dfc0331b7d3ed61c980c11d5d3ece275836e9f6318bc7c1862f0c523ec4470c95f060a23827d8c62f0c523ebe187830312093eb603e809e9f570ee47d4c4891e3d3e9e2208fa58e0e1d6a7d1c6e90c3914d629a8e109f431b043ac4f9f816a02cc65d4f9d80f202927cdc0c1016e30aa7ccc393071a34da62ec027005600a462e4f9787262f4a7cac11f052d3e4e15a811b05d93e467c88939060e240a7c8c3131f1f0c145164f8d8c06190c710872a9f1701b4176475d87321d727c4c6e90ef53e1e0c081949f0b085c0d34f8386260c1c18888d29f03135c1c0445d86e211727bfc0f30d261a6a7bec1ff1bed3dee19481ff0e7a17941804f798ada3d5a7bbc4cd0ea53dd61ab843c9ee70ecc1ec4f718bf619127b7c1251c6d3db60df82ca9ed707e417c4f698aae0c027b3c5fb1e9d3d960c684e29ec7064c2714f6184b21d4a390c6110b521c827afc5fd0ea53d760fa82209eb717d42f74f5983ea157a7abc35d09d13d560d182969ea7099474c474f83461d3a7a8c2d70c3d3bc62fa8ef09e9f18cc3ba86449e9b17d42764f4b80fa008a7a4c46108813d1e0d184ee9e8b133c30587529e871ba430f4f418d821da279fc6750d193cf629e86409e770dec0114f398346160c2794f378a7218ca17fc14305fd3cd61de8f1e9e67161c31e4f318b56157a74cc1ff1c6d107674c841c9e5f19ac3bf86449e5b17ec6e74f2b8ef219a43194f298ad618ca793c1f91bed3c960cd821c9c0b0ef47024f238c1e16843264f1f8b1202741f24dcf8e9a373c6e387791e3d1b6e36d86fe9e4318cc29a86408db3371436c4f1f8a7e190278ec35d0ada110438587050e5e1c0427084571e37142c1b885009e33050c71b4f0d869e0df277dc35d08820f4c377870a9dcb17fc77d84611b8e0dc438e8f0d0a013376230877699b7121c7724c2f99ba336c1f88c2e9e2f38b46e344bf891612fa78ac46108ad3c4e2bf85f10c693c463a5861b1e1f1c343ac4f0d8dd2142c30d4f0b8ea21de2784c2cd05213b9e2bf8ee68eef0d743bb4f078cd21d6a782c1e90a593c0e287861c9e0307e471b4eff8dd21c7277ec6730d7e06ba77dc4611b8e3be622b87150e393bde0ff82f89deb143c3b6c56d0ed91dde3bb8e549de7108c24384c49de3068c1484eef8ef23bb67168e549dd712242644ee983aa0724396474d9c5a19a43a64ee78be213b2772c5850c693b8e2a786349dc316a43294edf89c23b762208edb8e121cc2759c5710c6539ce1e18dd49ce315c472a8dfd0c65397e1e1847d08e1390637b871e9c7f0d746ca4e0588f611c26efc5a7093e19326eac47f08e1370e0ef81aa9b83079c296477788821b9438e476d86ba13823b3c1e70a611d962d3864c8ebf1c5422b44098aaa10223aec34f07011d5e230861a8cff009433f47558c5a39ca3a7c62f1bbd1c5e26787168e9b188471f474b8c1239c23a1c62d1cbd1cee3178dc088d312542344733863e3752396c4cf1b851c863158720845318bc114472b899e3aca235c62308d50a3e08d828e8e4f162470247258c463902270c4cd09c103ce01380f289f3133c27c41978052065a0ccc02903310656014819486bf00ac1af408f804a023a048c0250121022e012808a811b00940464093804a024a07ec03901f9028e01b80a2814b00dc05241b1807606c20d9c03b036506be01d81ae836b00ec0da4379807a0de2322c6230c8913ee26784fa8e0f1db438347118eda1caa360c7770d8119ee3bb867a8e1b1ddc39947018eee1c42004c74300111af63a186bc8d6b1d0c35a46838e861a0a347c7430d1d1b9e3a187008ccb1d5c332469d8eae1a7236dc7570dcd1b2636d86c8869b1c9c1a647098e4e1c32378c7270de115263a685488e071d343a546e98ebe1d72363c75f0d8d1b963af87088dc31d7c39646d78dae1b9236fc6d70e051b7636b86e88cf31c9433c46c58e4a1cea35fc7250d7d1ade39286b68cc71d9c33146c38ece1b820f9c76503e519863b286608d731d9435c45d58eaa1752360c74f0ba90d3636f834c8cf71b741a642618d86098233cc6c504c107ce36081f280a319ec02846738cf20142338c67300a1199e33880508013199c00446658cca0022331c66300113b661ae856d07b202241118ed7831a13a2711c58d099e388a38dc7790eda1c6c2374e478c46391a17bc62705ed18ce31086328c93188c324446f8c4a11ba236c62508d9138e26684e289cf133427344e5899a1392274c4cd09d13ae63158eb89d6f135475b4dcd8c5e3732744c62f1d1139163158e449cc718ac7314df9805e37e2172c04505c9386e3148e1a9c3b165c70e4df78c5e) (ReplayFast.packedGroup 6 0x23a7dfc0b71f7d3d6e2698f5aa10b071484250a1823e42827ebc1cb1fad3c0e2fe8f028cf7134433d434d89a20d320a0c581028142ae0f190eea1270e948554f87838a3e1a7f7c5631fdd413e2a690929fa3047c7e8474b8b2a1d2a80ac57720293e160ef8f849f3f02dc7cf4f9b81863e6a774c6031dd1397e24c8e5e8e5b180c396472b8c061caa823c399208d4136198904ca0770e8c82b4fcf8c1e3f3a79cc5f51e713c361cc8f0c85cb0e641724df1806237c27aec5ab015a0902795c4cf0e7e190a745cf2b205909ce7148273027638da3aac2d70c390f6e7ac83db043d0506246904e827b027426983bd0eaa0f9c2af813d02820d947454269849a3d720fdc5f503461c9c81d81fb03ee008c13480f5052d44166ed8648a207184c2844e8f83ca3a3a880c5a50a0943fe1d485c521fb079c29946cb8ea21b2c15650fb8726030c33350f9874e119a87bc5850c7900760378069042e3e1400e809ea1eb00e408586749e9b06947a681a6832f06040cb50f38a9e1032878c5ab08153ece1d28fb2a1df13ac0d450ed8afa1732875c5570aba1042874c021034d439e2b883b307a543962d483330c9d438e2468fc2a1c33c046f690df827e04ec70f50dd87620f4a11fc39b06fd08de11f8557046d436e4db8dbd144943660ff82fca1af15fc82750d59ed6161c2ef863ca1a737dc2f990d18aa218f2867c7710e5e13a27f2c5631fc93c4630484611e2103ae1b390b906a2101a074c0eb01d143360c081aea19700ac1c68676a1930fac7ce50c7802a003409083a700e104be097808ca18b1aa40bf50c387960232860c677044b1ab40bf421b843615441125041a08205fa85fc3a506d542f61d18466a177048c1d58466814701cc0514f5b84c63d6a85cc34f07320d9a85bc0bd07a2023285ac075011942ce0f48070a16302c41e883f51f79029603980b1014942be09182ec8ca3184432850ad801a0054038428b8016004c0384001979a0002143c1e90a5d020e07c8287051617ba040c0810106157a855c4eb06d13efe1fa80a483af0e947df418783ae061a2d3c5a70ca91a162ff861f0eb21c0422d409181221a147c3408f841e023a854c021003e0dac03680f88d57041c06c86ab01f9429e0e28181033142960f481e109dd428e1cc84051e19428614582eea13f01e4051509d889e2cba388c7110e692df61a1834516f9426e1a18339172942660428e1ea127156c8494b5b8082010c7dd4b098152021a13ec27d16b60a0c584509781662bd284acdc50c89424e1119065044142462d98b4ca11f2c040888b4ea11b161c2ed908b891618f2049c3d1017a024a844c10501aa03f2843c23115e1293e26a8a4f06ba295c528c50d14a1293e28a850f06ba293a83cc4d309aa26244c68511131541d683a8bbf071a2f4a75ed0791d7a2d92842c2831f0d420e2e18528962304540868b109bdf156c83f85e90bd6134c26a84d90bb6010c6f781c10532387c14982b901d9420615c81c0a0ff00c40168222a0fb02e483dc0750115419626984d91f6d09fe832899484fb09fc13e8b029f2b0b9c7ca82eca0f3073c0e58b58a0ef00ac0148b5ea0eb0e541c88bb69d37060474d4ad98172030456c50738cea19c434080018d260002838c3dd06d941be013802b1615416682c8b00a0db0a245e3506ba02e16da834c5c51e09419e036806f05dd3f6e2b18fdaa0cb14344cd5063817201d4045812f825e05fa830c4d309aa07a4297806d05dd2f1e26984d9178d417e26f8b48a0bb2fbc5ef861917453b7e2b6835d1dbd416e5e0843f17bd41665a4843f169d415e26984d706d5415636286729f0313547c05051805e41425edc6b90ccd2f1e0f081a8965b2f1c5ed844f1659414e12685caa0a3037c03f8e1ea09f17c431e504d8b4e12a46dd504b8b1e17ec7084f478bea3d1a27fc39f09fd41262a58551047913fe0ee84fea08f0d3c1b55045823a410e1ce8466a0831aa481fc69301e540f60ed81c09bf304646fc4187830e069281dc58106ca13ca81cc589044505f6020803f02f940de1de847b08e940d6092846e9e870c7439282d71e861dea819c3251b7540c61ae9006a05f12546e7502d8c0e38427f0cfe10eb140ae3ac861e8ba711bc335877f1c3917462e9854b0ba140a62bd842f0b911d2e267874aa04f18cc6fe8ec49e0f18cc783861a999f0ce46984cc79976333c19d8cc69e23164426785111e211c363868768a04b1dc438185b4a047145430d5021863a384280fc50d0b1a389280ecfed0c35406e30d8f0f09f1406630e90178dd21d2217cc26b05f138962b48e24a02b14942cc85c8a02715242ea50119f123842807c49f1e45403616c825b0ea21d6c30e500b8e5e1c7a804d00507b1401e27083d3200b1bc4398500389361932800c1e303553ffe1d2836e9ffb09643604ffb86ee387424b877d0dee0fe238bc3770e2d3fe613185ee9fef142c12185b69fb7163c2fd85151fb63842715c4231c553c263be877b0e5e1ba4271861d031a3c227eec2431fb93f8e7f1877c9feb068c2c1821c9fe71c443a34fa39f461dea7f8c51509c63fb430e4fef8a2a13827f6c7110eb53fae3978f649fd337147084fe784d203d41494fe58a1a13827f1c7030b6d3f866e286409fbf385c3204fdd831a087276bc35b1dad3d1e2c18f469fb7385c2da4fd98772))) (q (q (ReplayFast.packedGroup 6 0x90c6bf4e7d8b0e122c86b863d0bae140c8a08508954b090c8c5896104b21804267858d0a222a943aa8a1d0eb6435c8ac847d142535fe16b86010b0e08740c6848b21ae3fc450e47679cde196432d87671afe3e3c49c4d7f9afe28a418289349aff128c8dd84a31cfa16a41998fcf0caa17e47538d7f11ea09148a84d7f8a22133c3138d7e9d4f0c144974e7d920a26d41998fcf1446163428890168ecf196c32c8e6f0ece39f47538f0ea08b18243a94f0f86062682753ce6f0cb2196c3b38e7d1d4e0c0c4ce4ea7894646ec73786590cb61d9c73e862709463a9c2d483331f9e19542fc8f0f0606265a787c4cf0a223e848ab4e7d894628b4514895f05b207d41998fcf14463c3c0d68f111eba2812552c5630a2a41ac88647678946196c32c91c30ece46ec55c8627094618ac4f2825f0b5207d41998fcf0caa2acc1ed85f9099e163455485630a1a3d143a887490e6a16dc73d84fa8ecf189c251865b0cb218ac2d481f523760ccc7e786550bf20f6c7668767154a2784557850f1aff097c7d087548ecf35fc18c89df229627642c68e7d13920cec0569193236226fa1edcf391e8e1d9c1ed4d7f8a5235fc4ec8aa122d20b5c78781ad1eb935fe28a9187229611844e48d7f015a12f40bd9045081139f62c685150ac63c0c7878761035a1c0c73e51d5835a0b341624e79827239e28e3c489013a472c8e351d3899e17f48ac51d18a163d1a891c2672245470e251865b0cb218ac5168a2923a216a40fa8333238619547e785e114463d641dc8f1114094746198904d1f9e28147888a228e47118422146d58c4e1c7439187530daa15162a282f6a39f07ec1a851cd812a05621a9c1fb06a544de2449136a39703dc8cd5169954245a453a51c9876a11b28e3c5890aae3f2c81c907f034210c22d3c49f0b4d448e0fb9122a38b153c2ae82229cf3126c23f8e78a3270ee48c943db83ea0d442c481f509a63ce40d183daa387470c1a8c4d30b063ce41a891b8a38728b451489b513ee46f450d51c183fa06ec0c551bf806200b410d51bd86ba44bc7f68feea37716a48dbc32f1b75461e266862704be461a7adc40f236e13ba1a9cf391e8e3d6c1a991b6a3733ce47a391b7874a0d9a8dac42307720f928d9c305123d3d562fa8f54a3630d748c251af861e24f27b0c6011ec146b61fa8d30a3570ec41ec51a98196027a8d3c14b0445469655685990a1e2ada8d1c5750a9146860cd8222a33f0ca4744519d84d63daa8cdc489013a05728ccc3b508dd396e2c88e5aa32f019c03282eca32b14442db5155a2aa268416789e4a2ab0b5c8aa5193884610328c8cab9154a143c557518f8a2a2aca8c6c32905f545fe1ae917f231139b60fc8e6c9db31cbc3778ed8a317122c7e24ff18ac63fc28c4c3b308d94356245832721a90296039808b0d16029268fcd1f068a33128c3c6011f4244ba8c2c5630a2a3fbc8c1cff30b6d46063608728a2ff402c274517d8772394a8bdc5a50a110d461a8855ea2f315541ef517786a20db28bac1e505d945ce2b1851506ba0ecc270900b08d945c68688e36a2df067c011516d864e3df28b5c5ff08c2187a4f3d16713460b3c4f34cc9867233228aec12101f1453628a8d669cf706b473d5147826e128c8ae91469be337c411c824103be45328b4cf11155144862868ab6a003158c286901f1fe63d8a7eac1bf1fa93db60f382549ad3184c7b64d5fa24211c2648cd691922114c6af4d678a222a8a6adc5a50376062c800850298e3359c638843f1ab5459e16c82d7129d4596020803f02f53e967d2861aa2c7033c12a435986b210f2540ca9b09222a028b0ca91092229da8afc48b21ad3a560218e9485fb07fc09b82fc85f30be48aec5571b753c3e2fe858d0a2213ec787861ca2b70f841f280331c51405e71290170ea945663128750a2af1d5430e915585b225323b3c3a50ecd454e2518dfea2a316344f288f50a2215a423085b7202e186a8a7c2ed052945360638254a29727844f28f1113bd452625080ad02f1451e13583230601394e2d58e52a28b0c748164f179d02124c78b8778a1ef121c87b4feb8a2a158c7f1904b04861df47f5821ca28707a48a0c39f0a6544fe2be85cea27b15f42e684b507923c960fb8f24a277098c0cd9132a27306fc3098fc9058a142c166861ca26f02740ac51358b3e09342be85cb043a142c0c69130a26707f40dc818aa26315ac271512f8a2a1d52896c49d225711fc1e444398afa1224217809d0e4e0f940cd8e2887930f1c0a2847308ea10ec1e48022878f10e41e38470a2530ef404e858907cd1d563008754a24f00c4030802f00be0bb409851259f2a0a42891c19b031544862f4855ea23f04dc76bc2651e013786217809d1fa60f8476b8726886310c46f0511d9fc617ec1a0911b8a2a44667d1904a9fc7163c2b1904b0a2a3f8a88bc5a51f9206fc2858e7ca22b07d42be855ea22736f47e49111873e0df27d5c4231f55443e23f82fea21b14548834e438afa0f0c7214fb78b1240e47db82208e8718ec2a78742a03340642db510b8ade14548838fed1ec544267c4904a886b10cc21a510785a6180430e4f2b8c463caa745c5651d1502460e280908107047c0414f438bf63d0a6f7c54d1bdd3ed608a8fb49dab011476a468588c21a12877c10702fd3fee2cb8ffaa05b163c816408f8176) (ReplayFast.packedGroup 6 0x13542698a1486a316a470a83258bc20f120cec15b0aca18cc3b786e9033a0d442a191d9064a28d47b491db12a13da62b286330ed21c6472a8dff891e46ea51ac5650c661dbc37491dc864b056c6ff8a35064a451a51ac565146a18ca6ffc12502b615946ff86329c7b09ac1928f69206537fe3b487191caa123c71e45438aca18cc3b487190ee21c0c8c4846d1c9614fc1da848f23ae28d42a1831311f128d63b786e923b625022a1c3250c223f3c2d389091bfe28d21a8c19d0aca18cc3b4871906a247642a1912f0aca18cc3b487190ee21c0c4d388e51caa123c1998fcf135e16346ffc5111c49150e092826523190d462b286330ed21c648c48e4b091e475c6ff91bb134d0be619282f8833b159431987690e321dbc374819d06a2150c8ec912f23bb24fc8edc2d922d547662b2863323af1dbc7b0c6e90ecd150e09283291b990d462b286330ed21c643b78621231211b47258543091e46ec6ff89511ec2269a0cec5650c661da438c876f0dd21dc4397862b0b5207d41a8819d024a3b5c3b3822f225f46ec247849f1caa3b144f5476785ae45aa274c3330ca908be4d38f0f135906768c48e4b091e37fc8dd89ef225e269a0adc76702b613a432e8abe827b0ef431684890b1202748948f1f096a10ac70283c9078e0dac2f681f7033a04f410f822f0315470e2c885b6a08b133c82244e99cde1d9c0ad8a2f09d20c0c4d1513384da44ca8dfc3c3093211d28d2c41307a5438e1e18e5289d31d9c87184e8a307159c8c1876ca30f111c7b9915781de02240a944e99cde1d9c0ad8a2f09d23f14182893a8b5f0d7426683b30ace1cbc37785490eda16bc1e950e38916197a274c7670cbd10e60dc912c85330cb46b4415b89d210e42c28e6f0ece056c14c90e322ad461604e8f1f1fa60f8410f83bb03ad44f60778442954b10fc66f443989d21d9c32f842f119e232c737815b05320c0c1828aa5127a122404e8fd3226e04cc21c44e989d2122c737876702b60a648ab876714c213a425d8e6f02b60a6423f8a9d0cbe0c1449e857d0b3e07d412690ed04423fd42858089155a40161ae856d09c239f68028f7289d339bc3b3815b053213a489e915689d31d9c737815b0532455c3b38e6f02b60a642748305127913a63b38a611cfa197c12684e89cfb1d9c737815b053227a4182893d0cbe093473e5181827212742395169899e16542a45167956e474c3ad515786062a921b3c57d21da12d421983c906ce067427844ef8826117c26044e9919e098c2be81f5214a088410e8aad011206341ae856d09d21cc439786f10ec23dcc54e84ef20d542962fa8f391e8e068c7aa8ef1214a0e9410d80991be544f632e8fc5060a24da73ece6f0ece056c14c825f0c02197c3138305127a15f40fa8ff5043a2ab40c684cd06ba15b472fd18109d12a964d2865d133d13be46788cb0a163d1c8d2913c853328c432e8a2a82b71d9c2d6865f091613bc73e8aa50ece0a640ad83031cbd436e374916a9cbf16b432f90db1cbd09be1378022a1b7435c7d581f521b61c9c0c68303132225ec2b184e30b22460a0adce7d060613bc73e87670b5a197c0ad8e5f860a238a6afc5ab078612641e481fd1abd056e4b7858721ae18f44c885dd1eca25ec72f815aa2a3164480b514d9e2226628a5c5ab0786157a787c35d1fdd0a6612284ef1cfa1d9c14c8f0e82b725bc4c8815b130d0a663b385ad0cbe161c12181f50442026427790d7043a0a6431e85df0bae2a948df914b065a0b128a5c2991d96177c2eb906703c201c408d832d059513be3b385ad0cbe122c3b385ad0cbe369427751438d7206ba5bfc1bf05891116207835b088913be3b38e7d16fe16b4277865ea283049423a510d8c2606fc164510b9f92450c6de44ef860a13ba86dc50b1f9245326d2c58521c530866d283d118413d261ad80ef088d13be48990d71e9224aa222c4ef052a142c0778444a0d717fc3ab5009827205527d2c35d20123fba222cfa5088939f63b38e6f1cfa241c835830f12c141ae3b38e6f0b5a197c2f990f713f2122c86b8a1d1e930d747f787310e123d2276dc35d1fde3b6c2235017882a16d273ec7670b5a197c2c38aa5053639bc73e8a1308fa435c31e8a1d0bba397c5038f6513f20ef470284b507be3c3478890da9ecb164428a856306ba10547f78ff30b6939f673787670b5a197c2c3848b21ae28742b1851502b627e47d5809d1cfa281c2c891850b6e0d6c3a483e70dc23d948e2415b8ac60ecc1ae91731fde049439886f10e120f64223808901de056a73ec2431aff07d47264aa58ece39bc5528d7f1cfa26da7c7c49d1d4f04e481b4e7d860a23da6bfce7d154a1d9c2d6865f1cde35fc2f88ea7060a3c3e18188e29d4f241c4b0910b143939f655287670b5a197c73785f31afd14ae29591749aff43dc6bf830522be244c8de892a9aff43dc4fc91bd22be2872552c767154a35fc73e8303129d39f65528d7f0ece459c2d6865f03ea122c86b8e7d031a1c9c1818991237a25ba73ec6011fe20c0c4c84d7f8ece2dfe2d6918b0cbd1b5636a9188954b1d9c2d6865f1cde26dc8c582e703ea2a9451285a516fe09248c585ad0916435c73e8a1d053246f439389f896ff39bc3b385ad1afe197a552ce6f0ece16b432f8ea72316258412c860105ae133c2888aa50eaa2dfc7d04ea783ea)) (q (ReplayFast.packedGroup 6 0x196c0ad813d058b0c1c517413d800e0d9c32d813d1186231c887417d893a38120aac47f093a11cc2f185ed02aa0cb40be843905890d9e0ad830706cd1af61318ef08b831dbc372844086cf056c003865b027a0d9c35e45bb82863d4a1b3c0070b3e04f423f865b02b615f412683670b9a208c2858cdf09a315c4268436788fe12d41e385bb085210bc2e085c70826196c72e8cdf10422094503857107620d9c3198a1d0ee20d7437783d28d7b0c4c48387b30d79337e4fc883f1082443a411c59f0af609348c285cc827b056c183813c903f14947e4478f899e3d7a325c46120d6192c220440f8346103c7a48f54827b056c3c780070cb604f4509881f062624823c7c13d0f1e001c32d815b10460c444b04823800e196c0ad857b085e208c4a4c313120d208e412882103f6287489b88231e511e3e3c7813c90471da438c876f0dca1224092846d1c960ebc24783df06b6130422f84408f1f001c0ad865b22da1e3c40fc1f9049a3932130c11b1cd104f613080070cb604f472789f8827b001c32d8261027a393c509413d82b6001c32d85710c661da438c82611caa4624092813d09220cb44a4413d8ae218cc3b48719027a4622232c2571d310986003865b08ca09840ad451ba2d628ba130c9e70622268c4b7857104c111960ad80070cb645b45178a1313f226dc2b882d70c0218cc3b8876f0dde1b9437487550c3e0e5c23283130a1615c440f882304ea241c7a38a1d06ba146c7b990e7088e02f48394cd39bfa3ca2003c15b0c62001c32f4cd18ab217ba2d3c4a10b4d28d608a906292ff188482246618cc219f24a4d149140d23be22587529027137c1af4155805a00bc0aa47e784ca38da3f2c3950ce91f8e1ae90dc8f1f0c4436bc31311c51af63da910e8c97142c1ad84ec8c5709ac1908f6a8b4f108c8be44fb864e4522222c35d230d10ae260815708be44f220bd16d130d0f6e1998e78800f056c1838006878b0cec2db4353808601142844185830a450c87d43258b1a46520cec51520d5001e0ad8007033a289c8cf831312650676003815b22a60674189890085f31244762419f8ece26c20cec62b0666128c7e78a1f033e26c43088dbb048e204c40a8353033a285c8e387710a1e27cc397876c833f067c123c31112b5067e16b819d0ede1ba43aa8f030a163d1c50b419d902620543198f290ae2285c0fd89f2800f056c003915306660be48a9819f09363f3c0ce91bb1365067e8a98565141e18cc3b487190666067c12389b3033a0be61898902848f18442d38a031bfe3b120cfc60f1f9e169c2478ec5140506762b286330ee21ce43b7862b0c4228842c6860b1e8a09644ae85a903ea0f6c50c850d1c4639ec70c413d824a38ea003c15b000e1af416682d905ae06740cf82f90936091c24d8e050bda177423d83c70b120ef423d91291f5200cc21585ff08c204f41b587bd0346111217cc9ab094646ea0cfc19d05ae0b640cf82f9066a0d0c32584b308c23342117c58d0a2217f427d419f833e126c192419f86523c9c8ce8944833b0b5c16c8565033a18cc3b8876f0e5e1ba41e2849b082e25248dd849b0fce1f8c49f822f08fe0f24133819f23810f162b2819d059a0b6416b86330ede1ba44aa89ab04c618441e2864b058a105c0df8a0a878b46ec4d543518ee218ca0cec565033a18cc3b8835105ae128c1e244178a2241aa1e2c703078a0ca47e791bb13990f162c685111c4a46ec475419d833a0d4624d83290ed506762b286330ee21c0c39c82d906a20ca479383c512c612bc24f8971033a396a1e2cf271f9e25fa1a8c1f90aca163428885fd09f616dc0d682430b520ca411c42f986260be2192c143206d0be617c88eb0f1a1e3c8874301883202e42dc853f07ad036e751817e800f056c2b286330ed21c641e2800701b6091c247849f1d8a0c4c47d42478626091a097c075017204ba123d1bb11c9036e00383c502b6159431987690e321af406d8e57091e192c25784b31b8e14fc0ce8e190c3235ec19e8cde833b0cec1a38cd281b7159431987690e3211b4725853f091e28d42d49033062637b44774007878a06740ad83010d7a128c19287e5000e16c42b286330ed21dc439c87030ede1ba406d87e505ba0b6c16c86e51c2a0f2c31085150a3a186430b84410886035c1238565082e16e42c88350882f105c1a846799efe03f2123c0510ce61b5c33c835e800f0b7416d85650c661da43b7820707961b9412380070b631594268c6330ede0ede374906a83e7035c07940079c2a159431085150a3a18642d8866700a2110436b835f09a2001400383b703e619ba33cc4d1000e19e436046bd8d7a056a3f2d1bb0fc938e606b810d20813856013802b088d25268dd89ae86a30d448dd83b913510c962b286330ed21c64236853f1c9628d41d7876f0dd241ac247835086030f140ad85650c661da438c876f0dd21dc439c81f9064a049476b80db0d7a0b644a4848f0c96127c762830104d6250a4a4ce3d129237b62d0860f1c711af62b282618c66436c3b740db8c42133c2c685110bfa13ec2a186c1030a0b6416d80db035e1af41304325833a16240ad85650c661da438c846d1c960ebc24785a9064a37b251ac5650c661dbc37487710e7214442fe84f90892186a1a8c51506a1150e28885fd0c390f168ec815a86a316a431583511eb2) (ReplayFast.packedGroup 6 0x400c2f184709d0f122c09c849d1dc5396e2c3863a9c8b10bc1f283e11f960eec85f902899bf167c8144be7884a101a2dac4a30b6915060368540860302fc1804bd58a22143c4c547658cb23772369c48b0da51c1e37286e90c951b562bf84e88da302b40a346398a9e18f22a0c065086d14f62858ee6881f04e40ba42f5881e128c17a840f05ee001c1998e44881f0bdc17a82d705360c0c18383050a7a269446588cf127a15f42078a9d093a4502207c2f505ee097c2078aad099a40ca207cf470a1614948b3875485eb0bdc00382f50793128c77043638ace396a17ac2f508fe0bd42a0840f05ee0c1c55e8a83060a24f424e8303134a233c46583c7079207dc0cd872714c246e47b28aac85eb150417b86390da2150432f840f06320b5c17b860104be189c14d8307157a2a0c18183050b220ed424489a5127a298436a8f650ace105417a8aad202646e479c8ba117aa0d8c8cb84368c73150417b86390da30c1c54e46398a82197c31c4545824a44da29ec007091614f2207c40f08fe0c6416b825f237e04948b584610eb6337c3688544881f103c2a0830705ee001c54e900f151e11842678cde881f0c1c17b80070a820b5c300825f05362f9c24f900f0eca1d9c2f2875b0e0e45648e983051d9a2e844978583081e0b9a5f3cbe7060e0bdc0038541157a0c1424484a1127a298476d83b30ace2ab418189a51e723d1c1ad850b1e921d5422f8761098e1bbc8d24be785ee001c31cc60104be1d9c5f3875a8a83122c17b800705ae0a6c29ec6390be60b9c6b742f78a7a1d0c7b08e87092614f424582f7063e3d848258303130214f47e2854092e704941eb47438af21974365c48b0c75150617b831f1ec2412c182891a85ef14f47b08e87091e0c7c3008e110a821b2c1e1847d05ed1b2e181853d1ec23a1c247831f0c0238442cb854104be11f43a190d705ee19744b9854f1f8514f618391fb063e3d84743904b0d9614f424991b28d97124c54a453d863e3d8474386011c2214f48fd8ea105ae0c7c12f862703ea093436581ad23dd47ee183847f06063d84743848f063e180470885970a82412c17b854f078629ec4bc91fb060a245a8fdc85b10ba45061268f2522550bde8a082f6a30f15e432e863a869f0d3c1b44f619ec21dea829c57d0b3e414a8c2c59d08153fde2cb91849ea316647a84fa59e8e3fdc7fa4be797ce4562399c55507cd1b4e2f9863885ef0c7c12f862705ee1ccc8c386d2828b0dec0a2497392ea3e944b951f98852128426251798af610bc1d583a322f240a2777ceef0c9147de8f58f5b892a3d6a3a1c47d0e8547be2d591eea3eb07d42cf824d047147ce29f846ea3e3157411d51ef815a08ea8f6c59712e947ae2cb84950c913b8e23984750bba3b8a8f3c47f23cd47a60fa823aa3cf127409c91e3098604840ab51e5a3c6048c26151e3898643e426251e1851205728efc0df22b947762cc85048b6b1224277c42f098910ae4f889ff231204948a443d78856056420983d6877f186c27785b4812f025c1df83e4a3b70dc422d51d98a221caa081c1190205475e2c284810c7510e62bb85f50871467e8cf86349ed31dd479445358a6a14dc29e8f690c6540761ae901ca383166478d4df38aca18ca216c1e51be50d86216836107bd3d062668f411e51468e020803f02e50f5e04483d69ffb0ef42408ffd233f17742384fa59f4a412a815ceb30eea38726bdcd7b2055467609c91be9d17163c745519583ea3fd28c3c53d0ea5407628a901d1fdd46161d891a28a6b18843a887530ef21dbc29a517d8a2213e23a0c5fb0e8145ce26a852917dd3ff62c28ffca2af16643098f1a84ef14542b185fb0efa1dec7d2872f0dd2138c13b861c9f4b13342fd86231e153b6e2b383b322e63b6c7d2812522ad45be2f98636a28f02b40bd475f8ebe1dea8a1c557044113b62bb84ec8a6b14d4319472d8a1e1cb227ec59309f93cde71686691e6e11b289ecf1b0edd44d678683e69e3717fc23087150dd2115c78d906aa25f37e40a9426f8ac61522136c26d04dd44a60fa9134a22b1184670443989d210e287dc3a1080d439e0a184851c6e157423b50dd806200bc14b4f2b8b263caa86dceef0c8939b609b8e6c9edf18943b787690ea61c6412b8f6f231142562c790629c4f389c72a50738b06103a787d04b1d923c3a831c3b31e2d41162498cdca08302b411b503388c2337a63dcc7b1b6610fc6c94f4388c23d0a0a4c1491d313ff6240863c9fd3165c7084e0f8ad2383a7e7d0950eb13ea62498dce9e5f124c797846a9f4f1ba489c4fa1865a44e27bfc6131d6d3dae0a18e3a9c33163c70c4f699fd21da27afc62d0b3e37a27adcddb1d8939662cf8e589d73167c88a420582860812308c61106623ae27acc4611ad53d4629285cc9e933e9c09e4ef1884a0ee41f14e7b849a35fa71ec45922d603ec71e4e79884a0ee478f4e5d84ca07e48708727033609ca72bc3a106dd38f61668df48cf3035408286789c472494287892c9bff17fc3604dc788c2371a6f6c0d50cf1371e6dd813c973345ac5cc8dbb8eb235ee3008ffc99bf189c12f86011f4204f2342c37101f60b343424a0784c603dc1718292904717fc7d0906a89e70e8c1b744e9806600c42794439a2de3d6a195c32b1ef90d9e2d484e882b70544098413d8c023d42003c367000e)))) (q (q (ReplayFast.packedGroup 6 0x28960de85f3144a2dfc55c858f0c0a124c71385a714b92dfe0de8ab38c0a3ea2512c5f3037a289418d830714fe2a8e24a8f5b1c8d28960de8623028a13342f98a25157229fc51685630b2212541da8aa30efa1de42a48e2d03d6400a551c1bd0be6391c73a831d15661f9c4f24a258ad638bc7948a790ed2163c6e28e8093b7163c32349c58a1a1d2a4ddc50d0ed906f62f981bd157e45b416247e78bea0cae196910b147506f62eb84a306cd02ae2d181bd081a101c0558f3a828b17d40a2832b0fce0c4c88f89269233049474c47e78bea0514195830714311c9e2c487e6828b45b40a2428d864e37da0a2c9db0bf60cac0a2848f1b9e0a342d285f50bae1c9c5048499139627f20a2c28d0b4a276c2fd832b0bea176c0a289bb1d660c4c183891913dd16a62ef85a90ef5246648c8dc2937717ec2ef876f0b531ba47d0414593b617ec19585f5028a27142cb85a90ed237146ea8e108b53276c2fd832b0bea05144e2902f051a16942ee85db1d660c4c4dd8dc31c0a16a24e5ce1d0377125c78d877a828b0cac4ed828d0bea05143b78eb30b4e26ea0a2c4610bae16941a985fb0bba1ba478d813d0c36124c3f5850b1396140c2808fb9037605124edc28d13b628940038f22944b128c4ed49c593fa0bd44e245398bae289431985391dc928962eb913c93b717d45518a25064e276a551c32d13b52a1e8c48dfd1d6528ee2ef85d716fd276e7be85f50e4e28723f3d1c71cb91b461a085b68b530bd44e54329891202742c48e44851b0a342d48329000e1c82194c28d0bea0ca41958f7d060e2872327c57b102516a6194828d0bea16a47be8a248b530a342eb85a9000e193a194c28d065617d4194832d06662892194c3210652276c55184cf05ae180400381ff0b761f9c54581251e6e1d6c3aa85430a162a9c2cf90291ede2932146c28d064e0c5c2fd832b0bea177436886430ef61de438a86691d661c9c4f7891914123814247849908c2115c1bb89fc9233373c24a8e3c8e4f0c1c19546d1884e0bd419689d6851b1b441468de90bea17747be8a86851b37a419585f50bba39cc3bc86691d660c347b18a3b123207d4393828d233539ce2fd85dd0c8638443228a850b2e123c7398a6e9c7b169c4fe46d18bf60cac2fa86d11e2e3ea454246d18da23df419585f51bab17ec81785dd06362a1e7b18a088da317d43688a87063627f2543c5df1ded1b4625085a70bea0cac6f48f7d1c7a17746ea8a3b1d66394c368877108520dc439c91d9150d38f61e1831b141137a62fd8fa90655370e5048de911fd360e2fe85650a223c1a386c565045e1c343194a4b8bae1c543748e3c9437165c24a864088d7124c882846a942b0ed450a432b8bea17cc5548a4b155a001c19584a3143619446e14a4b8bea17cc5548a4b064e0cb46c14dc385ea27626c1c9d905ea286a525c5f50be62aa47d185f50be6292c7278a1a949717cc2fa8aa90bf6177418d8a4b1b8647dc53a84a10926360a525c48908fe292c544901d8926436a7d1c9d905ea3df450d4f178bba3d8a6e1cf63151126ee4f782f5137534362fd8fa30e8128964ed82f5143928862d6865e943f18fc0034a0b8a221434554420b84160f62291d0550a4509de13b874093ff353c6e18d0c93e339548058f7892b30e741c04763875242ca215c2d90c39109e3b189f1084e3e3c5054427884e1d8c4f88a2108c217fc2438da512b2372416c87591b8a287c51289ff1de610ac0034a259c3a124400391e51ae1287e25184a1144a38744ff47638ec6288250ac5971e2d26be2c78f168ec7109c2308763135e282c220835d142a15fc2f8864b0eb638b472a848f0926289432c8ee0935f11842ff842708fa26bc32e8a1f203a435c50a504d87861b424d7ce87084d1d8e21387051b8a1d8c505849d08fa11c41e38a251c3a27fc1e181468ec71c243b187050e32118472a82f9092627fc512904d027a26ba511c24506c5109e2138a22a2b304e47dc4427884e001c21383c9144919461988650a297124473844278c0a109c7d48a0a884f3e3c4f88eb30ed2371423f8e1d13fe0f0c24e83c7028f02b47298147084e0e028a0c4931ce1438e2fd8640a06709643a8453d8e9a1de2215c423090e3bcc260845f144217ec32e8a1f0a7a1c743bd846920960c5c215453d8dca1ba422090230c360d6c29e8a14a043181c810442b8856169c4ff5013a0d63e247404e9b838a3a6a751c3a3006600fc0638e8e9b8f02cc8778ea3213d336e6a68c6b087e34ea5d2c00719b52e86003829b05ce0b5c5d28ba11b8e404c4d287e10fba0bd44b0829b05ce0b5c3008007221e2e844c3831311c635bc0fc848912de3dbe7b78eb2a0270a6c17382d7000e122c6b74639877210941ef42058c721214102500f80121a94095500388de04943f34e65884a16747324f3183fe3cc27fad1311d5a3ca27f6cf6315393f2e0fa824d1fe90eee1d9854886c30eec1b04e5989a645ca409c62f1cb10e461c888129bd318b46f44f658c5a452a7a8c5771ea13d8e23f91809e9318147f444fd8c0613f2778c57b1de1129625290e28e7715bc7b144718cb211c231cc485028638dc2ef86390e750fa601d83e89dcf142c2878501156d3b8e285850f0a022ac2766c56f0a1e3d8c7f68f0288e3126c23e84710c6a467c2eb8555200511c624d854b0a9e) (q (ReplayFast.packedGroup 6 0x1224291917908ce01ac66f8123023a4434297419d9ce61db2055c1bd05ea16a40a285f30bbe02ac3ad86691c1a3ca451840ab837a02ac3aa417d815616a40de81450be6177c83581650eb619a40ce817d081a27a417a8e0d146110360a281bd015641ac14fcb7f0eb506767948a6082fb05142f981bd0b5202ac835875b0cd205f42ff84611c561f9c2d38ab7150616341bb8eac82fb3ca455e4165815605140de84611dbd02ae2068145037a143c2d480ab02ca397452a4165881a02ac72e819c815729dc0a281bd0a1e145428585a9156237b40a281bd0a2a16a40be8a970bbe02ac53e8165123247220b2c14519a61032055c1bd028a14542d485d70a1e2ac42d18ee306e2142c2ff84610a060ee4206817d152e108c45b88b30c42177c2ee8f290a723d043b7848f0dca1c5437491930886116c8b580ef01f60b3414f89e3015637d40b280ec9bdb28ac17a8fc913c529de53b85a90a161664003902894ef05f42068145037a143c2d48a9119a63b9c53b8ec5091e37b2773c145037a143c2d485151562142c0038e649c7f17fc78a417d8bba05f23f1ca3105ea27a2206c5d70be605140de85a90a2a2af4285850f156e3adc2cc85dd000e40a43f18a610b9217442a7822d081a2a0c71f84911fd938fe2eb85f3028a06f42d4850f156e3b9c28a8abd0b3217d482380070a1640a45308eeb1c7d10362068eeb891e11842ff8f1c8fc705142d485f3037a145455e850b0a1e2adc0a285a90be610bc530856d08522a0c20987e30dda1ba40de8fc90ece27a2773c50f0a2a2af455b85991dcd39760a285c1037937b60de81450b52001c13a8f290ede1b94374848909863394262845f088604f40868ded193a047487c419d8b523bac0de916d13f20bd44e0832d028a06f42d48eeb0be62984794916d13f20bd44e085d70bfe11843b787150dd20674835916b14b6142c16685990a0239746fa4a4b837a17fc5254eeb8b52001c2518f228e233bd4388872a86770d742fd858f0a2a3fbc8d887290e5e37143b08e11067618724efc5fb13bd16a678b85a88e57143c3954e039c06394a772c9c305ee27ea2e0c4610b811cb650882f713a517061ae85c11d6516a62d483070e59277e88490228b5316a44ef4ead8a1e406a4efc5f3037a1cb417b89d30bbe0c6c19689df151e1a1651d8dbd0d0a35a2396c5f30e5a16a48b68a108b53124c2d4472d8b52124c0de814522da3ab43b786e90e5a1d9c4d54ead9cfa28341898eb311fa39ec4f6472d865a06f42fd86e90e5a3b942134e7d8ad61454794858f0bf61dc43b787690e061ba46e285b70c3a0cec8254e739d5a3aca72ec0fb23b50efe3b083be93bf397432149cb8a2a405a368c7030da107360e691308b5306f42fd89cb13be19042cb8eeb1b9e39cc2ee817d0b52169c4e149df828a3da44e5c1bd1e8606f473985fb028a17cc2ed85d70b523c1c4ef85a508c239344f0857b1cfa272c3bd89c90c8a0ee44098e9e9e0f06f478381448b5306f42d4831b1ee21dec2fd832d149516a60de81450b52393c2138f078a1e39d4380c3b70ef516a60de85fb0e0216a47b84ee58bbe3e82380c1bd0bf6177c18b91391b7a1d641b887011e293ae650282f7139139f68e089de8db31c6436c4ddb9bb6286a739c5df1ce605240de8e7d1dd605142f98eb9137e41144e94eb99c9e39ce73e81bd028a17cc78b8e7313ee41145084e739e2e06f473e8eeb0bf617cc18d8eb9065a39ca75cc9bf21b6274a739c1bd0bf619143bd86e91cfa17cc2ef8e732272294c86d8a8e9cfb05147948eeb1cfa3b940de83070bf617743b787690dd2371473a86410c8a109c18b91590b2e17ec2ef9139135139f673e81bd0bf605142b58eb91e9d39f60a281bd060e15ac77585fb0bbe39f46e7842713da26ac7598f4f0ede0c5c7d34eeb9e8606f2772c5df02913ae618b8f7c9cfb3da473a4e739cea39763bd872d8dd21cdc0de81450bbe175c39691d51e05292e0de8461149539362fd87411f12408a5edcbdb0369391618e87249c7b0c6c7234e2b9e5205126fec3b90b3a10bc2bd84070912411c715420b8dde0ec41058ff68a8f151c1054b7f8cd23ca20decdfd16fe06f26fecf171bfa45b45074dfd860e06f2201c55d080609026fbc2430479129e25383669bc312246f04523885e3baa0dec5f30a462afc0de85d7117b196c87245d986ba111a2a4c4a10811148e2ec85f3037a05142ee916d145a148c45e854902fa2a622a4ca7f0b2e188c26683b5063637a43be85490ade39ec49c4de9892a391a45ec5a70a4717cc29188bd092e29fa45ec5230be606f46ea84931531148e2f98a5d028a176445e88b9037a16b42ee85231bd1375621484a48a470ecc2b6835d0c4613344f88e550eee1c7c38e872f0dde1524372876d07b20f4c2c98447039e0e5405e81110a4517662f985d9127207bc8b68a2c8bb306f42f9824d0afa176454c853b03d6051410e8221031a02245128e4d14b928961ae8e7d1ef117662f985d9145a177c0f58f188bb317cc0de81eb03de24e42ed857d1eca0c6c2ec8eb9028a3d7c52e8a7f049a14ec7e3818d1eae1ca46e28f48837b3c5c5128dd5037a2a4c2c781451bee3ca43b48dc50c0a38426eac3171e2e28940de831b1ba937de51285f30bba37a67b18a989b7314a46dc4dd59efa283a6e1c307084d) (ReplayFast.packedGroup 6 0x28c24a4c31115550cc65908b2f09ee2c9a111c22309aa176c2e585eb0522378c2a9855b09a61364198805b00b200fc0d3823b211a09346e088b70cbe37b2198c5cb0bd6176c14983310ab615347568e371612252477082211fce3b4c118800717612c262f5855b1d5a38dc2ed85cb05222c247838a3096133ab42e585eb0bb60a441828b091e0f42341d28db89613172c2f583310bb63f9c70f85590ab624f404a8b089d5b172c2f583310bb60a4c06f8eab826a387a2e5c5cb04463cd482b4e679cce0e5c1ca8bce9ccf3e5c5ee4e2b87960db26b3c56b219e3ca255acb5f214e2db2558c4d509b240f2555c7dd06260c1c7334aa795aa2b6c21f8ac48b97001c5558aa7156a088c2a9854d0b9645d408f8b1895572a9c55a82230aa615340918ab10246154c2a68aaa956345d42e54aaba2ea12f42e642538a9a156c83f855300e2094c8768aab04392a9e26c84d31ace07840d3908d156a2a9c32f8bee954f13642698d6703c2069c846803109aa2a9c55883071d5a14344568e73084d2ac626984d51c552a9e26984d515622a9c28784729acf15342ed908b0cbe359a72ec1e522c5383672e8b529acf2ad42698bef17822d9c26f8d67154d2e2e7068b8a9ce7156c2f58e7296ff134c26a83a920d12ad626a822303d2134c7c5852e9383270452f82f513f1088e1118ab50cba2dfa748c3ab16b52dfe5bf822299a707a44cc4b5b83ce14e21d2c4d309b2334a171ceab062a0c344b04223800e088c1718bee8447088c7488ab509a613540f4852f13320e941d58b5b21062c640a884c896b707a44cc8b5a9dd70c0c5184ee786220c1c4b04b5b8aa615345ad4ee1805a156c2f590511c6e252404a80f51c3d0e9626984d503d20e92733c5530ab217ac2a689610fc243844714b5b800e173a111c4d909a63a447278e6705c2088c0d382691569088e727822316b625261838948874b0e9429742238ab615341114b19a0b62c62733ce910ab615345e382231ccd3a5e5648b43041e2cfa748cdb905c62ad47488b530b862d52748c343173e170c5d14e679f062d6e49e830514612aae018855b0a9a08840d080cd00e1264626984d90062077c74b81a685c7142c55a8e9105c626442698aab0a162d6c003905c96b7134c4c88ab50a160b8c731811d16b6399c1288e929ccf154c2a683a71ccd2d6e1278ab493230b8c7708e6309aa3b9c5ad850b156a154c2f5854d0bb6264483281df0526046421a8e67800e17224c8c4d51cce0b8c2f584d30bb60a4418889909dc33b8455a4ee79156143c4614ee18a163a462a685531d210b8e285854d156a154c1718e91800e172a171ce67000e3b8426a8e9103ca0b8a771c3a120ad0b8e55a850b0a9a154c2e485eb09a613542ed831113220b8c86e84349dc32ad428580071cce134c829831312553afe2f085eb0bce13542ed839b1da93ab62698897112a154c2ac85eb0a9a0c1c8708a1c9d2322b428788c69ce7437c71b4e6789a613545568ab70a1e2afa731c5e10bd60b1c1158fba9cbb417c59f4e2ba2422ab25bfc54d0bb618da55acb7f000e2ad2706cb07087e2e026facb6717460a0458c406789a6135403480670a590dfe26a84d706fd2ad672c84d5156937b626a8bef156b359c28a850d1569359e26984d51ace2aaa6efc50d230536e65be8b4506822d0a669c1df034d33465a9909116852f9e5d1834316a92dfe5bf800709a62a9c26a8be71561313e1f2836c81cb039484c4be788e6143c5f74b7f89a613542944999875214e24c8c9a31322143c4cc4abb874e3a4227ece751c4213f255cc54b21e52a4e2b88511204a3aca53ccc4b07ee366253bcdad1b420fc46274a578cd23aca52ac59d008a00fc1dc8e668c1f165c87145a18b42183c1a94a4b80ae016c23343ff8b3a153c1ff85c8944f0e741d384068da315942c785fb0da20cd419b90188da315942c785fb20964464368877c93bb181c18e8ebe9397214c42880229337266c4e5848f0ed5272e193899b88fe0f6c515919d1267125c50048bd82861cf623f91be88e711cc55d86538946126e0038ee088e7126c55c847315662a4a24dce6f144e122c1818305093519462498e5488e711fc24e8472893724cc7e2899a88e7126c55d813908ea11cc81b91bf0a9e177452b8a791c3a1de43348eb30c7a2ae224dc63f000e19442aa849b0ca5194624d85f5827211d22f9c50b0e9511e63168cd108f109be266826e8b5312a4770453989aa134c297431f863e40b21aac5090a060d5488844a783c6069a22dcdc50e32124c8f98e80866302ac018802f05290a7e0558061006200bc02f914e837b160c85241458cb6398a055c0ab09460cc40a281bd08b602ac2d485d7117a001c791829f13950cc605585a9094e02ac198845b028a123c525876f1e51116e05585a90946116c253c0070ca1116e2eb85f3037a16a405589dd094622f425381450bea001c39e8f230fce116c28a82f50a72274c24889c893bb001c6ef445b88c2109c22d8a04939717fc230906b204604f428789dc894f02ac2eb84a692330ee45f347e793c20bd4514475b80763a6a29ccf231b71116e2ff83770b2a3ab2206c59113950dfe1cf837e84d315f4134417d8ad6409a0b2c57b085e0ef423d83de815717cc2d4840d0156059453040ab8b5210342f9817d000e02ac4f485f50bbe))) (q (q (ReplayFast.packedGroup 6 0x2f41e58b4b007a19fa1bfc5530a9a33442e6847284172d4c7718b4d09a6136426b81e1178e41b40d38275160240ec5a7811105e641c40138207072a156c2a68ac9044202f4000820b045a2d02179c5591e3e079a13fc4d504fe41e2159c55309a6153426a852916b6173a147c06705660a3a172cbd307e22f22159c4d507d60b945a583f105650b7e0998eaa851f019c14782b2854f134c26a82a685673b8c5a642a78b8a3702150c2b915610a3e0338b51016e134c26b836d07960f747de8ac884a72f642278b2a8423254c4bc830d11ad079e26984d706d905be269904681bf2cb406f8449089a2c9a06fcbc308a62ca206cc68b0115021e02c805b0a71019e043806702de2d2419c8ba680cf2c9403380d91671019e0438067161600bc06f813502d22c2470f40d9969203645dd41af807e3d2a06cc10701b2019c585815115aa01d40d7907d0d0219f434e86b30d4603f4095829b06060d0c6f18b9716da41b47c38b5e836b037470f4087810e2eea0b3c03f1555021e5de82a11692059c1a28339010e2e020b3c06716160374017804102ce1eca0d7c207042608445af83a51701059e033814d1615021e1188ba680cf2d240438b97067a0d1c5d38b810456019c5b64087836a079c0d7869309a613640438ad5005a01fc7c28b5f05062d2408680f301a6035470f80411649021e04381af179a0a3c0b38af100e6094c045416782ce079c0d786931692043407980d502be2c920b3c167051f02e45a4416784ea079c0d78bcd051e022c0398af102ce2ef4734811b05430a9c592428f810e094e10381e5019e09542e38bc083cf2ce406b81af0d262d2408680f304ea2f1c1418b5e810f021c0dacb81068a2d22043cb49010e2bc41298ad500e606bc0f38b6d05e600ec0da8bcd004e04346f68b5f038a4302129c4d909a63e145af808703ca079c5b681af0d621a4c07785530ab617ac2ed829705064214103825300fe2ce406b80f3020a2c94147824084a715642a691a907be053c59c8b4901ae3ab2043c1e716da0bcc12981b5169204345af81c504622e9c043829b05562c9408d917484a700fc0f281af179a134c26c8031178e069c7c28275040e2b54000907b020a2ce40728b2483cf06d45db81e7018602dc5c0822d15e106d61c381b483cf094c55882b9164a04140f3829b004e19dc34f908884a7134c26c82530d3e1a3c1508b81045a2bc405180a715aa0fac1f88f85176a2d7c1bf81cf177d0a8655882b3066e2e9a0d7c69b035e094e1508ab0835f009c5b6803b035e2c94082851904a619c416f82f3880a2eda16fc1af164a0b7c1d3839b05e62ee2202c0c116910b7e0d78b250bc217ac2f384d50bb60b7c5dc8ed505e7113c5da42df835e2c9415384b11779094e26a84d7070e06d46698bbf07160e045da41b589a6135412941af836a06bc5c0429d8162028a0dac1b5174e154c2ad824302d608ea129c28720e906d618b85530ab608e40d7c11b22ea2db401d86bb004e17842a984d30a9a136414d829d00820ad408d82df0caa2f041798bbf0d9e072c0da84f7176a06bc0c08b5f00622f1c0f081a7211a197c1298435073a2edc2e68bb91f0a044456a80bd0ce10bce2a98bc10ab6134c26a908304710b7e16f810d16910b7e15a8ba705361aec01384d309b2146416f8bbf0d9e082c0d7818116be00c45e381e1034e3c9c1798af1016a02c42e142f38082135426b80e516720bcc21384f7176a10141c242df8996046c020829b00761aec16f81e909a61364018807113320e1c5db8671017a030c2e1cad51f0a2e0228cc1c703962e047708bbe8997046c02084d309aa01a426581c5038e072c5af8b81177e264478244cb815e01a401d84d309aa19c43678287177d0b7e8668b5e853b0a6c34d829c854f135426b844d08a62ee44ac8bb485430ae414d829da1122c92105c03b039619c20f3c03b00722db415c8b2480cf019c0898b4880cf170c03381e7039200ec26984d9010e0e947c2820715aa00943388667179a1ae40d780030115021e01d8b5f20ee060477e406783ce019c01781c9007615642ad84d309b20a941508b25174e010406e8e1f02d605840438b4915e22ce47c281130416427c83b8f3e83cf079c5e0420b8166421a033cb49059a146416f82a7053a2c2c5af82810302043c83781c9035a00ec56084cb0b862f040f386710cea199c74d86b10dfe1ae41038ab50362019c2b78bbf09ee14345da8f8107360e745db8bb91f6a1084003820b0ba9079e26984d5070e1b3c0f38bbe8d9f0e1c1c58f81176914662f585db0526419216fcb0b021e41bc0e481ad00762d7c0c08281035e1aec35c86b10d9e2ad416f85c31dc2199c28c8bbe9dc3134c26a90831781170e2e18b8116920cf40599087174d170e05f8b4883cf079c2e1852c9d5b04340794ded874a081c0454de3956207045cb834717012e8e05980bf15d924b62c7859312592c8e287850d08e52c1e59180dd160d2c262a9855b1d29172e5cf82a116ed088e00382230b962e8c19e8b5480cf170c03341c189aa13640ec81c0955700bc26c84d7010a037c01149499742268a033c0671ed91ece0a88ed28447172c26982230f66005402b8ecb0fc203e413e47b38446252484687b30fba238c1828e7312c11ece18783030f6639cc48349499292232c4d283031ce6) (ReplayFast.packedGroup 6 0x34c021822b021e0a84577804f0c320ddc539410f95ee00f421f8ae320a205ca069c0b30006013475f8af3007a019c07e8afd09b2134c7c28ae909be2bac27b804f03ca13642698f850aa6156c2f585db15fe171c72e8f95211a0904197865e809f2bdc57e84d309aa2bbc30c8a9e809b02cc0018ebf15e600f403380fd15fa13642698f8515d2137c01680af09aa0e9c0268ae500da2bac27b88851d1e398c57782a513ad01361d3807d007a02cc0018ebf15e60d2c03380fd15fa13642698f8515d2137c01680af0bc21354020811d1d1e01c457781d915d613dc537804d0dc60e441e584370962051457d8497044501360c0804f009a1afc35b86c50366429c169852080fb000c75f85530ab2104425880b300062bdc01e843f15c6054457c406d808607047478e62808f10040964003800600fc016807d0266387a001c03f005a01f470f8067045a03f426c84d31f0a011c2f085eb09aa01b405682310452079c09680d302da000c1b38b5916c22d7411184f7021d034e069803d0ab217a42f584d5163603b458f8b21164e0cc40a8818106963f5c213847703621aea096c4d509ae08fa001c03d03ce137c03e8067005a08b42f085e90bd6134c26a85db010a05b423c83671d7e088c0018b15160a04b4586400380fa17841b38223007a137c01f802d1c3e034c1168283000504b624984f71509000e025804d01e61a4434a86a30d6a429c0cc8b3516ea000c249812c83cf019c03e823100da00fc0168e1f01a608b407e84d909a63e14025804d165e2ddc5b28baf010a2c5c5f785c703ce03cc34886950d721ad48668f870b96081c72e41e7962e13642698f8505062d920d8c03d0056134c26a818109be198c0948a8481fb0ea4153406d80ce01f401f802d1c3e17a42f580fb01da08c403680d300ce08b401f804b015e03f475f81b105560a945d48b95089e079408f8abb175906c65b58b6f0546113c5b48b7103ca431a036c067046200fc11684d909a63e1402686a10d7e01b40d8833916d506c626c84d31f0a00b402680af05560a945ae8b95030207945bf811f036201c45d7839b09ee2ea2036c6bf06722d748668b6a80cf02fc06085e90bd62e8c0368b87007e01f40168e1f00ce03ec5c6814f02a203b2033c03f005a01f470f8b0701de00f41ad8b8b096e2e3201ec067207600f403384d309ae12241b641b583d236fa04bc4d309aa14542888884810b01040da403d80ce134c26b90bf00ce3b8c01e406d817e02e4567403d810a019c733838703ce01b414782e5012e2bdc574803d022a00a40e780510dbe2bd41c382f309a6135c82b806907320db41e58421083616b412a82b8812f0214033803309a6153426c84d7043e04545888107165203740208023012e0db210fc2e5010a019c1c381e700da0a3c733803304fe087c75e81cf00860b7c599421f80ce0e1c0f3821f006e4304042421f8052087c1bf814b16650b96042806d051e019c57e8bdd022a05fc353868920ae029c1cc82e4857316cc57683f11709094e12082b902e5059e1298bc480db059c03384c920ae01b41c384c10a9a17842a985eb07ba17341169175046205b416543dd8a9a0bbc7e1816f943e197a0b3c067070e079c0b3816e870f01bc82b41e78ab2134c26c84d7034e3c7c1b6416f810a0a3c1c38e6700ce079c57e8aef15d2075401490c1007b00f40b78af283cf02140f38387822a08460898b9a83cf079c042828f1cce019c2ac84d30a9a135c13f82110296313a1bfc029004a2b2a13fc37f0109084601b8b3d166e2ccc0ea80292181079e042828f1cce019c2ac84d309b2079c5888f1f20ae411c02d806f034e2be401b837f04fa2cec10f85eb0bb60a542a6806703ce025c0198e1f01a6156478f8085051e437c31e827f207e08421bfc0db213d0a3e060909684ff19c475e909b04562df2108c5590aa6102c5718b0d161e0fc4108421f804e00a4581420b8462426a0b3c085213605c4260409197ba42745e4408f89aa41e413f8b230a2a264a042c28f00ce134c26b8ae7217e3b8c5a9820b167e073c014803f0066135426c8b4d072a021481d8b4f01222d0c1bf80c3011e1acc87a8b1d01ba387c03e8e9702ce076c840416796823e1c13a8df8811f059c598868116a2134c26b907106da2b241e58075011d02465a684d309ae024405e83dd1591043e18d84268123082c59f822d1682021481d8b4f02ce2d4c5a68395039e00a401f803309b2135c0488ac900fa008c06980dd163a042c1c34091968200ec5988b53169a0e5459f81cf0052134c26b8075012219c45e690c306d902465988075168240ec5a7810b163a079c1e58df904ea084c048408596a62d341ca8b01080a2b2405e821f010a043c0888b451d462d3a042c20b167e08b45a0803b16a6073c014803309a6135c3388bcd010a2cc471590b4810b08b45a0803f09b2135c04280e500462c74069838787d20aac1188b46843f2d342028ac9017a2c045a9839504162cfc0e78029007e00cc2a9855b0a9a33442e68e97043e1e941c380e5163a041426984d71c5619fa1c3c7a515922c04598907b0d0219d40888386880b135c26983dd86da0f745a84387a0762d3a1bfcb4516a618641bf420b96a6082c5a281d51dc62d341ca84d309b2135c81d8b4f022e18641bf8f85074a2b24103836d208e)) (q (ReplayFast.packedGroup 6 0x18402f805d00c6003c08e800d021e036472781490022018402f805d00c6003c72a871d0dca1c7c397806d0bf6188c266835d0ada27c477a84e10bb21d4c285827b025905263e18303101104b67e487ca81b3047444687d310e227c40c9805381ca1eaa008c80f06061f1a006c10f00c2017c02e8063001e1274242811d00be0184177802f006200cc6858c791b2235b41ae82810f8d002e45d846100c2017c02e806301b2003c0f388bb079601b43118053001a002c008812d10ea39543bb871d0cd62244372877f08861d044578439103e1f5c453827b0f1d04b6030805f00ba018c06c800f08fe119c017802d006636c46c68c7b096a308206cc8bb00da17ec311805f005e00b401980610ff2052411187d705d603640968c1517ea2b4c21f8d7a825b22ec0a4822301b2018402f82eb005e00cc031812d1176052411180d900c2017c17587d70ff2079c0368623045208f41e8802f047e31bc25d8c72847f10fc5cc423d805e00cc1418c6c845300cc25c84b71aba0f446b241e79176017c0178031006601840f3814904460bac06c822918b633b421f83d119e233cc25b8cee83cf017c02e806100c6003c11e806100be0174031800f006200cc11f81e7005e00c413f8c61087e341a13fc031006633da11fc06100be0174031800f006200cc11f8cf9095e33ea11fc23f005e00c41e8827f095a33fc21f8c5e84ff00bc0188d09087e318a11fc031006612ac25b8cf907a2340a11ec02f005a00c40198bf31806302421f8c050956301a114c05f005a00c403082eb01b23002111c265053d087e0c98ff483d32144760879483cf33dc68583d1096234020eccec1110d07060879126836706c43e982cf0fe906c616b82d90f6d06be66b8aa518b1034e017803318e635746b8843f1ade12ac6b5406d80da194c0698821021e0c0c3ee419985b231c20bdc67908b105b605690eb1eb905961bb845682931fe417a881a828f051c17a880f023a206a0a3c7eb023a1fe2096c46718e101b60368137000e3dea06cc7f90fae0b4c45d406d9c9e1ff4461806d1741034e3fe88c305ea2082051c07301620364051406d91861ff414f82f504ca2082007c0d300e200b4019848f2376003c036812d1de206640a3816510f5051e01680331de2125c0b28842825b20fc249849710563754413406d81a601c4007806d0022123c8dd8147107e124c24b882b104e41340968380828f034c038806d0022123c8dd814722260df40cc852d029205b40bd8497109a1434428417b91661434455416d82da217c455887b06ee11ec6ce416d891e125c753884282933a4c24b8846828f0cb406980710022123c05683b9028e06fc0a4412d8a663f22036c0d300e2003c1968011091e01b4249849702da3f240df91130a4a3d74056812c82db05ec01880330a6205b42788581104d05ee2bb84e90bba05b44218e05104d01b601680310066123c8dd883f0b0213a427885dd118601b42988ef10332381443d406d8bbe0cb4342400f865a034c0388011091e0a2c856806d02f6003c05683c3028e3f240df852502933d74096c23703ea0952007c01106fa444c1e5848f2376003c42f88ab06ee04b421b88b3082a11fc6cb412d8aee3c5c274400f823a0f2c0078011092e213442d812d13963b0421c8795062a1efa096c12d1d661dbc4bf825702920c6c401417b891e46ec0bd819910f6125c42141998926124442f417b823a123c8dd817b119605b47e485250a16230c2d888b282f702b408e832d091e124c43a816d1f9206fc292850b046e21ac1218e1882db02b4008803100660e040a38ec30a9e14c4278406d865a034c0388011091e46ec0b6838100da06640bd85ab015a43ac11e82430926218c4338ec30b26377c4354199891e034c038816d00220e04826817b891e46ec069807102da01b424b884706ba2134019817b0892119c42b852f0a1e363a0bdc71110ad01b60088381005e00b4455889500da21ec23f900880db15b41ae848f0766124442f80ad081210a4209806d116505b61968011091e3f242d28dbd037e444c20180ad1eba394c11b81f50b8a09520a2c35d1ba504b62b28e34823b17c436a410f8156098c86e40e583ea161c83f40d3891e00fc020832d02f50326021803f0aba1554120408581920212057c399069d02161cd8401086d01f605b90ca80db143480340678ada40c2027c04f1b160fc46c4404f87ee0fd46c340478006011c58e404b807a0d6c58c4047808e000c025815116a1012e02380030096053c5a8404b80ce011c0168003009602bc01e835b0bd217ac26984d901da013c5808ae701aa02dc05a8b4d16860e9c7c280fd00da2cfc7068b41050603cc34b90a6809b2f640268b1280cf000c5a7804d1601013e01684d909ae06ba026c43f0079011e0238003009a013c25b8b50809b000c0268b4f163a000c2278b4a809f02f40018b4c809b011c05e80031d7e2d32023cac9000702e4059800315b22b0c0268ac7008e2b5c229844f15ba12c456d404d8172000c0338ad901fa2b7c0598ac3045a2b340238ad709ee013c01f80e50099013e01e84d309aa00c444184df15950136026802f010a000c05c80b301522b0a026c153000703040018067051e08c419c8baa8007136403384d31f0a02cc01e80fd00062bf457484df1d7e2bcc03e804d15ee) (ReplayFast.packedGroup 6 0x1ea21a8c27f06a221bc3c483070622205c3e88ed706ce0494543883486a31e241b08307102d09fe0a088b900560e4443783510f520f04301827f090e0ec432e847321ae3eac44588551fca3b2450d427f828222e41c8886f004a00a441a827f22be222a1e0c0250052230400383b1078220d21d8c4871cb50dfe012802b0766159c1bf4351872221bc012802906a2001c70d83b0878309fc3b2888a86a30e44437802500520d44239865d07520ec641a827f1bba222a1d4c65d1c350d461c8886f06a2222c2f883a921ee20d21d4c569004a00ac7b986eb1b8a0c148a288171c9e1fca1c8c3910b0e15e42bf87a908e60d444454391872220d423888c108fa475c7fe90d70cba12644458b23070221521c8c47d0052435c31d863d111619742ee8f7908e6375c39888550de20e421cdc31d23ed0e662cf85c886a30d447f9901e86a3158c1a84285863a3d22013c029004e0b3c12c82848723009401583878762159c20a83d487031d2c7108e1c86fb47c487840e181c245721a8c02900561434272414182820df43e4414186a222940a08865090a1e1c10284271f8a0c143cf437d86a222940a088650f0e0814181842682830e043e48141110213341be842704b61894014802b004e385438587050e1e1cbc36086c909ce0a1430b889e82830d444528387028220ba1c3c02500560ecc1bf8351114a15b41c3438186a222941c08387a2be22021c0c351114a36944178025005209fa1bec351114a0e1c2c383911b4a3f141c0882f06fa15b4440439186a222941c381f9004a00ac01387c9072220bc04e848d02822fdc60d90a91f6d0e461c38e150e1e1b24382871903f200a40139189024a38dc12b889f05b20a121c3c351114a0094015879f070e1f2470a870b0e5e1bbc6e988810be243dc41783b30aea0f621c3c79f06a222946d2882f0aea0e061a888a5004a00ac6d2882f07660dfe1ec83810dd90df6132874e86a30dfc3c3802900560d444178d67110207ec18887c886a30df44258571070e1bbc1a84387804a00ac8d5437d86fa22642ce802b007a0e1c43283130f3e0e444178e331b850e4670a870b0dde009401585711ee50e1e1bf837d113200ac01e8e431b850df61be882f1d661dbc1c0c6e51c290df6015803d0b5a0e04213837d10ca18b41868fd90f3d0e06015803d0c5e3f641bfc3130f3d0df644c8565004a00ac1be882f07660f6437787711d650df63c3802900560c2c18687c90f3e07ec6b3888086db0c4418389508017002c73942ff80160bfa1b3c00b0e4d0816005820484db002c13643618016443a1aac00b22550d3e00584308677002c6af43318016473a197c00b225909ce005827283f7002c0fd430180163a3a179c00b1da10bae0058ed285cb002c1e042df801638a215cc00b1c3d0aae0058dea854f002c6f240238016008a038c00b00e10a8e6dd9106853f133481942978ace0c0214ac0290eb50a4e2b1840c852314ec2a3428f8b1e404a145c60508d5017e20a805e80fb18bc7984037806e01f2140c55506a909fe2b68a2484f715b48bf40f3820a03ca11fc57b06c108f60558a06845302ac7f3422381560a42107c0ab052d07a6055829283cf02ac2fb41d981563c220e0c1fd1ab5055609c8154836718942d741b18bf644620d4c5fb22350676527803c8293196c2da40db81b63efa079c0d501e5018e1e88062828f152c2a7840a825b15fc7e1411d822a044c30f410f9caa402c3b640e5884a15ec1dc83df06b600f440940d981560a52069c00b0ec501b609090bc80c702e485a4061892e393202fc3b10b220fe202ec587043608840c481a880a70fdc69e404f9826084c6754033809e311462383ef188500c62fd861e805f09647bb402d8eea37ca008c58f0b6d00362c78e248017002c189800c801f0c74745400d802201b4005800d0bf6017c02e806100c600b400783071b9e1e447b58798805b002c008800d0f1a0bd43c8822306221e2a008c06d00160034318863f00be00cc03080631d82197c016802f0b12160c41980110a660d740ce850f11363f2417687f105ae3572017c1f520fd00b60fa907f1d8201b4005800d00c2018c2c485830a6639f4036800b001a20b475986d10ed214446e28883228a3f243f5401183b21e72006c00b001a0c4c3d5400d801600b401881f5001a3acc81c8836801b002c76084730aca01b42c781f500be017403080630ee21da43818dc5228a1fd40078e7513b6228418b91168017004401780530016004401781c101b2018402f82ef023a0b64072879d021e1e4c00887a3005e01b40168033001a1e6477881e9092a1974069410f85b201b42fd805f00ba018403182772236003c76340d981ca1e2a017c011001600b4018883b0f5e07d481c4011861e0042006c585005a00cc006401183820c1473787ba801b0ef424083e68017002c006811d002222347378146802300440298011001a0d74030805f05da00c4019802f03661f4c0c98cec805f00bc018813080230d74030805f001a0bb4036805d0022043c06c820704aa0b5c0168031006633b460a820f1a41043e19d87f081b346f407287a280230d74030805f001a0bb40198ec1002203643c6401180c2017c00682ed005e00c4098835d00c2017c176803300221edc06cc2d70cba3572008c0310066064c0d88cec801b))))) (q (q (q (ReplayFast.packedGroup 6 0xfc420e46c587120de436d841e8c7318e4530468b8bf6404430f44ef8d9e284a270c9e70d9247dc270408f9cb237d404744cb941a12545004487890e13ba085c4cb0215173e05b853187ea3e72270c6c50b9e14c21c8c70f1305042e270868b0216314213fc39104fd1c9e01d8d128e370fd41f78c368e2f0c743038ea520411c4619681768d8b173c4bb44698d8a11a20b2c60902c91c3e4aa82f512891bfe17a89cc883b0e2420e4443876a110a155c2cb058e419c15546ed97f6328c1e88ca48d931b244a282d713051bae19386ea8d930b6436446eb893a1daa371c51508051b562c786b88d9f2a6c17a89d48d93260c16789d08d8b19ac3bf860e8d7f0ed41d989ea8d7729a417a89c28c6b15e432e86348b8b133c2e246b98c0a124c77740d984c603621acc0bb2321039e0738358815f45dc05744ff849a43b48f48f5109fd1ad68e88a1c8d670c744d542018c26080227cc5fd06a71634288822f09f206b41b8816c84030d4c100445d9b7a11746b446a1929a0bdc4d0469f86ee38fa34ec2f711e91a6e75c8a7e85f30ed470482f888bb03ec22e46978a2a1cea347c60d04bf097c3a946678b3e093489f41d38cce074a2aac54f0aaa17221ffc3ff23091a2e26584e118ad085e01e835b042d1a162f583a5041d19fe2a785550b9918ee2bc863a8cef098c0f44667868a0d0c692453b8a7643b210ac5510aae1732065c345067234ca040c0cb042a020205fc0c1017e35122e9c51503b10f9e1da85d28313061c0c48f5c87430e841f3465781563fe22dac5730b69194e04c80d08c7327dc52e82f7137d18be2fd8fe10c3918664b5850f12cd185e1a183391f9e187a300cdb3193a113c6cf434186820cdc19a8cb28683347c1a08cb48bef0e4c758841e8be30ed438d91ea8567154c2a682b30b9117a60918e688bcf325c64f84f71901175654c872d15390e9e1d183a68b9f0b5c16c89428b971f8c55f4251807e0114204424f849e0944038439b8c0e0e6a2e2c6230c063c2c73a45c394660d7453145b58ad6100a28cc5632031089e11382330abd145e28c8bf886bf145c1af40db8182036a19dc47f0675151e1218546899704342654197838a065a2d9c59d123111162b684448abb1634549433b8c5a0cea139c55d04e508ee2a58551047516c648382f511ed151e2aa855d1d5114e629c85468b5f2a04249849714d116567098e170021160606080bf1949092e125824900e115fe7ef85b88aeb158c2b484028a8f294452444f1940a0c0c4bc43f987f229e453b40c3816e030c61f43e189e2346a1d3c3a707c113c61528c9689cb162411044e38a961cca05ac4e50169006e3698e5b003603e2186c30d084d08661a18d6e8207138c278407f80fe027a029c053187103b62a6855907bd03762f585e901d901be06e810280d301bc10c406580d20194233421980d6119a10ac2150432157a29dc54b228514e628a851114890e0e1ce83828a630b3c4e3452d9f063eba172c2e508150cfe12288df05ae234219ec5ad17aa14544c442b9998e0cf41a3833f1aa502ee505918f154102e605d80bf017102ee05c80c301762ffa076c0ed0571149e19c8d2c844b030401c810721960892272c0bf09c902d627280c30169148601d867e827f04fc011451999060f4464344e78182139a278ccc3068634a21c5c4f11b5e0e2c6cc44f1872a0e246d140b989e202e40608c0e89e32ff405e8cba867b348c19e8d2c89d300fc062807089cf02cc62544e59f3e3e6c61c43538b4a0d4a271c34506823332270c10d09c102d605a8c2c8037006c04f44e18222041463f44cb820e045462944818af618e21f1cee514d1085e2a6855907c5074e66583411981074610b91a8838f074424081d3038e345a240c1d11a22072c69341d1839207540e88d1488fb07543f2447b9b5630941e88d9288f330fc1f88d4287f329dc1fa83ef1891013e605804e86e70dcc1fc44778b2a1c5a238cef905f111ae303829f853e1de222cc0ab09aa184c7fc418983120692221cffb0b660e0221cc25b04be253a21bc58f23d910d61dc85a3081502be05790fb06dd10c62c786051ddd10960569048880b15442a58e94855b181c1564265815609948b84403880623fc193840488071044201892a880b1094208892b08061012212c4251252104449588ed0862236c12c831d0c0e14d2212c425124a23b421888db059e1044495831d05ce19746ac44319efa104449588ff05ee249a212c927082224ac476841b8c0e0c747b08e128823287c1e4440d8b563762202ce4f11fd100e18389290606236c18d86d3091619747e18927124a158417b904b11da1df4381840300220d040d844038a1614447e4892288031b8437484e30c3a0634166822285a70b4c300861e8547145415143e986ba3b747bc41b9865a157417281b91eb908060df820087bb07940f0821a87b315e42cd86570b910f562428f32839b07540e6429984c6088a136c0ad02e908062d1910306f602b41968241040207f4136802302020a621e0c1df044509e6266828304f2397a077c0ef059a07a2040c081013d06de0db85271efd068e76b81f904ca3d542c181a3234d0eee31283ba876302748e28f1e872300940158c1d182a186460c42fb862e0bea072c48901c90d866878cfd09ee33a21a8c5931d0109fe13f83510626) (q (ReplayFast.packedGroup 6 0x384c3be877b0e5e1c0c3728303222e08844c28a8f04ae41cc4dd8a88844f11fc24585d484430c0c4c28fa51eee2a22058c091001e12242458221157a296451482270636181435c91f70162080453d42278916003c110809101490886048800f0912122c11082270b1e0cb484a89f706360a2c50a8125229228da113c221001e122c003832d157e013488a83391b010886048800f091612242e586391d3e1b5210bca15146d0246007847f0916024409b8e6d1ea6247c18789848123003c24580911c9e2af409b89e1073613ec53d40919c9e04dc007847f0916122404884fb042e26fc1cd8a36842f3a8472a866b0efe3a0a048c13713d23d4c042cba1157d003e23f8085001e2a5c04883071419024623f8489147a04dc75987691b8a024472789ce812340842cb84fb14cd003e042847f0912003c10b8221060e37cc3b48dc5053627b440588071c3a27ec10084270122283a110ca43000e37cc3b786e90ee21c0c377887910fa2a6c2ff84d1222a147428f8226842f393c007c08508fe003c2778df30ed237140e5831b063e412c4e841cba28a26aa007c47f0912072c10b800f1371085e75987691b8a04dc19391491c3a45144e141cb826e290c75987710e060c9c73691491242288c53640858442021455983071455021655982210912021418389f8810b085c23f84890916072c1968e71150e04948a481790cbe16bc2638413010a15746de9160844f0a5c08e90c08443393c10bc4891cde2acc18389c11d661dbc3748a2f0ece26da106c721095e46ea105c6bb13f507a6183824683c3124481341cb891e39c209fc2d503960ab209dc13b027d07562148eb4833b286416b89ac810311844fa4001800202020c2c0010cad059e000822681c30004070407d800201f20a9c0010c9d046600082b0822f000440940e9800203a2041c001010503f6000855e81eb00042f740ed8ae615c448940df892a11a206ec4951bb63b1204bc09708e5033e532901514c502c62c78593155d02a62a885570b91029e1838a0e814b1f9c2394097952e273c17b8a0c812337cc3b786e90ee21c0c2b286211b061c342ae83250a861e3c23181c90309023e2fe858d22f9021e7e4842680e7280c20a89f4809b118455f4003871a000a025c3ff0811011e32e8486807b02c4052401b8916006a005c49108e1000e1e880bd216e2fc421040018002292c02280410099000600080030bb6153431e4003808e000c25e800a8007000402384d509ae2d44001804b00e625640008be10ab22f9401e8bd1071a154c2a68bc5080e0d2c1f780870b5a173420f86c50df613dc3448b73045a029c57c408780022f441f78be5007a0d6c076845f09a613541ac80870a720d745398d8314dd021e01e834b09a611cc362850f14e101ce00084b317d1012e00084d309aa3a441d58b8d050e0d1c5ce40478016012c0008b51008e171c1a28b8c808f000426a84d70982011c2508384808f00045a88bd9022a00f41c7800b00960d6c2a9854d008e013408c8df904ea01cc2e683ad049d01ce001800109a613548418b8d068e2e7483682a116c62dcc1068294809b00040b3404b82de002a023c0010099002e5f4800180020114020800b1496037a005c4890002021c022804100b6134c25784ab095a0acc0058091012e0674447400b810e011402084d309aa222444e8b230121000600580010096033c07e855309761784256864d096e153403984331d7610b482e847f008d01ce2a685db0c6e00f426984d516aa2f7c5f78003071e04545f3826106b241b4115831106261b3a025c00109761cb2023c5af17d9002e00084b70976012a000c047042e154c00084b9007a134c2a684d500163a442e48bef17ae2b840ce83d10e9d011e0a880010972154c2a6800b09a613647c285eb041e3a442e485e9011d002e00084b90e5900060238001029a037424586c9007a01cc00581170152081c82780f505d608b40ea8153169a2b245a080bd07a214820a9c48b01ba00040a680470016082c054c5eb074a088c36d400b89b2135c08f800b1cd101ce26984d521062f9c5ad84d909ae002c8334047800203742ad854d0442053424584d909ae1b6c005c0f5004602a417540018916037400585eb000207a482782108003122c06e800b02a6078402584af000209a43428210800316ac01e835b0bc2154c32f865502c208c40239059218a00043428e6a8003081c8278275000209f4562807315c509f65e6800101162b12130c339176107862ad854d044217ac0f081e9042107862ad854d04420784387852c83c317ac26984d9094e083c83040dd8912122c0a8814f03c217ac26984d91f0a083c00582110bd6134c26c8f85041e002c01e809501ba098413e873306da0d7474e41e1891605440a7800b0bd6134c26c81e10a5a0844253870f03d107862ad854d012a087406e8def1b72154c2ad81e11f2608e23a7c539148d1cce01e84d312da0d744c741d58e6607540e58b688e672e7c0e48b768e5b1cb45aa420ba09e03d410582ea8e5b0d145c8470f807a0d6c2a684d903c23d3236dc55b0bd638dc10846cf96ce0a545bc4001807a0d6c0008aa68a5b17ac107855b0a9a0874108cf830a5a238208bc11704222d3a364c03d071a0e3c5e745ab9622423a08bc117022a2d121bec5ab06f916c62d8893a883b) (ReplayFast.packedGroup 6 0x2572059ce770faa08144ae8485060a237c78b8f3280fb03cc32e865908e6268c73f848911be0c144ae858f21ee435c2eb85dd0bbe02cc0618977077201f2059c98d1cfe122446f830512ba163c2b482450faa46d44bb83b5092a02cc381901f0b72265420981c104e60f92079c0f313421f5409d830712b903ce7d58977076a1f5409d895d0cb2268c18d84951c8e036e3bc80cb9c5a151423740c38c5226343118e7f0faa027446f830512ba439c4c183b5092a02cc381826f203e07ac4ca81c10b4a09cc07e40b38e3e1df423789db024a0bea046c091098101e60208c29008a31242278a4b1899013e11384ee800b353c6618005191a013c0b580ca809f00146468c3f011a32ac059804f1a9212b425b8179010a0ad4081404f82a2304c0028c8d1bf201e402784ab1aa2036c1fa8113007a0a24694404f8826304c6a68091022a28d42e8812f06ca013a059cc3f011a32ac059848918d604340bf86a70d123e740618d4907ea11e46a890b90956336a061c3eb095a12dc6a88cdb07ee0e3a046c005050e3232002cd4f000a352425b8d4d095a11346a84005800a353c0a88c13000a330c060810702fe1aa45e680c3216e023469d83cb2172350c07984531aa103ce6a784ab089e3532061cd4f00ea05346554005998603046a7810717262e3c63580c3182605fc35386a90d5a1a645e686930d861b9c84480f30536183412c90330d821d1c382808508be11041c683d1044a42dc0498271084200142b4835f2385030e6358cc30182353c5c98b8f018635342558d51074a43bc71c86a708a61aac34484551a8609641ce86c10e0a110411281c305a234a409184e907350e961d28d4e8187330c2098d4f08be131c06183a5829e32aa061c45f018243bc3538689089e336c0618d42873714c461f40c3a1463c3461f80c321910e3e7868d4285130a240274021804242aa1b2c3cb07a23ecc69d428782c2032a101c287192104ee09d8137040504ee04e81f91f6e09cc6fd809d0912138c0ac836502750dd64a4894e86db210443f810f112d0d6e04284c286b314442868a18868f0dd42898f8c867f0cfc181830713090cfe18d8585091a0cfc86b809d060625f41a38e7b13010d1e7f58fdb08263f4a19fc30311b10c7e04284c085d70ecc0d981eb1db10b5605980c107f50b1632c83c883bf091430282c512120b540ef890b00c240bc48842d5848a23e403083071221077e12280610b76077a162c24500c22444559890b060e22f447c41df92220c4446a418985b20cfa030ce6f031201840ef918b058a15e432e916e858b0c144864061831201840ef918b091604b418286e3121d018630280611c261dec374877d0e0606240ef800d231641ac48741df80c20c0c0ef896912d61814709877b0dd20bdc4a0906b0a1614447e4896683bf0c0c030896b0916197431a8f130bae25941628f7103be1dec30c83b6858b124c743896283bf3dc48e0877a831301840ef818912a1077e4fa848b015604b431a808113de277c4f9418980c227d424582d9031227cc32e808123f21a2c2cb89ea83130b640d490d713dd061e0c4818703be410214bc50b0a22021a030c31b1cde0184092813913da124c14b845b0e8a122c32e90d713ea27cc4f785150b1e158c1e28d0c852f0c6c737863f052d018618d8e6f0c7e018414bc48b23ce1b4c72d863b052e27ca030c31b1cde0c5c245865d21ae27d44f9914913de27ac0408060856704e439e42b192b60bd44a542ad8c0a3a04249875e8543262c1818a16852f0a5c187890711fa425447c429792a2255484a8960852b0b643454287889e11346b0427d87561554513426186ee002a123c9d315320bd450840a781564492042c091010a196c1e440858916029c123808522da172a042c48b014e091c04289e8848f029c23f84890916091c4e989bf13ca037c4e4820b13ca17ec74f901c848f029c123826122da122c244828684c3091c05380910b5a122424582e704c212ec1438327063a0e6c8aa827c850f181c74f901d0c7109f66628d551aa6045406085f684c3181c23f848b03aa0984193831d05ce13846ac426187361a6a123c0a708fe122c2ea81371ea6029c245847f15320b5c2ea8137063a0b9c4c28259048e12bc25d83270416355c6a9817714d60fcc07d8716848f0b5c7ac40a7814e091c244826104fa447c1438307136d0a1e4e08571058a0c1c3198a870ee21dbc09286ef0dca1ba422286b50ea909f68b683130b6109861308311129d09865d083111345091e053847f09de2a6c4ea80b1826e3d4c5d040a78162029c244824704c217ec18b8f7d026e3a246e7848f02f23eb4110426184c240bc105831d138d091e05380b1091209f42fd824684fb091c130c607137a38c410589c6848f04dc23285348163122423f80a7048e04dc058831721b102c673685fb016218cc3b48dc51c22165c09b820b122a0c547a98970848f28fc4e88eb30c0e0c743b48dc51c22165c534820b826e13ea053c48908fe02445598227014e17ec123858b0b2e164c1058429015a093c2a484ff0dfe109a127c307062623f2123ce11060e1de452b89ec845b35f46b9843f18e9089e18d86b2844344bc0bb40b18ae615c44854091882211fc244848b1d9e003c04880b1153a2a545208a110b1e159c113831b060a247c19681f50c0a))) (q (q (ReplayFast.packedGroup 6 0xa1c723877d0ef61ce4374816705f20bec084889302820fc464c8d1d054a1fec112852f061a22a20a0c045008601041f0872b0ff6089445441098bf61cbc008803f00f20c5c02280430082016402d81970282142c297861b044a069c1f883931a360f840e487830211069e02280411b32113c64c4141808a010c020838b23ba050444281cd0212326468e82a50fde44a41908240821300fc03c8045008600d402080b707e2325c68d83e102122f6a0cbc7390c46004401f8079008a010c01a804100b2016c27a83471dd214bc2f38109061a1e1417f83251b3202dc1f6847d0ce61a3435b81a7002200fc03c80450086346c2e88017040e065c1b08f85053a307a0d3c0450086005c02c85b5034e100c8b4820906c10c961f884f71a390bfe17f8f8c861b143c39582ff87e236ba17dc2fb117d0be618b8e470ef219a43bd86e90b2e00fc03c8057008a016417582f9117e0bfc451822505d90bfe02b805900b613d429785d122ea0c1c191881885f3015c02280430bf60be4317850b0ba247748ba830705fe3c0c191881085ff3ca444242f9808a010c449861d1e06142c8ee88a882cf0c5c723877d0e720be40089015115215dc2f9816685f3004480a82f911460bfc16682d706260b643f787a10d7a1f3217fc5770b2e18bc285839885f7004433383130f590be6008857702ce142c1c04167808a010c2e88b7b0aaa059a175cd6507e2358a143c85d0626199c3cb427183fe089a120c30d0f4108ee0649184844f010c01f859f04810046138823b002211cc32e88be8023089c250827104760a1c0088227091e001c174ce750ef61c5434f428790ba1974429423b84e2089c0088007091e39d43bd86e90efa1ce430184af050e0ba4288823b070210ac3e0423b895e08ec788885c847716b402a8043007e01647e28fc304aa08ea174c859117e271486b888e850f12841134271800e18c431f8a21044e0044003848f1cea1de43348eb3050e089c13884991052120c1754271850e089c0088007095e123c17483af04e220a478f82eb86261e5a138ce750ef2011401f918504e10ba614382270022001c2478e750ef238b4022803f0a92211423785c5024a0c4c12b87971e020a261838804850f089c0088007050e123c29e8e74850f0a1c24e8872850f0ddc2478e750ef61c5471f42718e9a21b2008c22704e20044003865d091e01140218287044a477428584a110b21fa47228f890ea90a1e42788a9093229544349141106100461388227095e123c0228043007e016402d82870b4200444308499086a168c43f88410a0a14cc73890d7119d004611384af008a010c174801110b222fc2d182890a09004600a8013002e006400884a1139500462fd84af091e011401f87410ef61ba4008843510ba36943e082f90855004624787410efa1c0c25782eb10ba20a42b3801105f3145486b88488023010c01f8011001a090c6f3879685d7123c3a0877d0e060114021803f0b461414205850b05d6018441e42eb8ace151c00842e98b423942143c4af091e011401f884f113a228c24f8147115a17ec3a0877b0dd20a1c72888a8850f0bac7e1842b0f9909c61138271143e228c45684af091e183c3be87790e5e19a414382e905d6197c45483130f420be43e68f47110a15ac7598de110610be6247860f0ef61ba42fd84611b910bae32e889d0a2a435c44242e9891e183c3bd86e90bf61d5a143c48f0c1e1dec37485fb0a161d5a138c227091e011402185a104e20ba428582870cba08942cc85250a12179417585f9000e165c307862f0ef60b6416b87ed0f7215ac20042eb919e1fec2cb82d70c5d0a1e11384af05d2168402c805b050e197a174c04500864402138c4af008a010c13888bf0cba0a2428385050bae152c7998fc30f5a0b4618780468513016402d8287a1ae14ca138c5a1118e123c02280430c62197c11291dd0fee14947228f69111d089e50f8227050e09c40038491076a00fc0208e1d0ef238b481a8174850f089c143827310ed0a1e01f804104e605d409b8307101909ce01f8041081d09c601f80450812015c02d885d04e2211423f8467098109c601f804508122acc430422780ae016c233822684df074c6a0422789161302112c04500861664881420582b2477c0ae41d3987a0fc46a341c185ae0b3c023412f895218fc24d411f86a61cdc3a480ad023e0c940f58df6823f133c2c6851106a61cd439b82e90e920ebc7014113934a03f67738eea81673b9c4d2407d88fe12747b1813902ae10ec8df84751bf203e48ae83af02ee05d408f84c309820c5c050841302aa001c302807d0166125c37c40b386221a6a03ec47f027246fc24e8f630876055c8ae84c3000e01f44a9830712f101f603e8139092e11fc24e832f02ae007c6fc80f902ee05d408f823103a501f63ec83070f79011e05989a11cde2574313807d1d0e122c4c18f131cb6263446f84cd0ade07bc02384a1094625dc4d183b50636165c39f8f48808f02cc4d0848b00fa131420984c308be39bc4ae8e5b11be07bc789898d0ade133474389830c4e030c4b580471de611cc4bb859105f1030e1d98efa816701f405991e7130502ce55989a3079201f67428307134202cc4c180c300fa25aa079c2eb0e3d030e18389a10cb2268c32e84730b1e02cc8318982816711fc3ea80b305fe) (ReplayFast.packedGroup 6 0x11cc2458fc521ae396c00390d50bf6188c01982b1060626c450b831d053e1c92019c0970e86122c7e290d71cb6001c86a8f330bba3d8c32c805d02c6058407f815f1bf2466c03084730bf6020c22f84bd2086119c1d182a108120d743bb803314cd020e8cd808d1cae08b40a080e880bb025c86a848b1cb6196400390d71e663f143a1805d0132052c04e84730bba3d8c2fd85df0bae122c04182c70556048c833836f00c201ac0a0d0db067206ba041c4730bba3d8c18b85fb00c2436c035c9810606283202ec0970266122c79985df0bba175c86b8fc50c52057404180f9058e0b24035822b00b9025e3a1848b1f8a396c00390d51e6644dc0ab8df90282122c0ab85dd1ec6177c2eb865900c2025c19682c70596076c850409788e617ec17380970562436c16c8cc8828317747b18473091e05d40bb80ad09960cb418182b0827719dc0a88268822f0b840d08298821312148ce410583ea093419680ad1d1903a618b831b1d122832030c06114b503562a084c881a70cb421484a12292394c09980b6819307d4022405980b20042061c4af097612e40464011802204ea05bc0110371027e00882e480f7004412540798022456a038c0110369016e00880d280b300441b3405780220d5202ac011069d0146008833a809700440de404580220cc2021c011065d010600881fa807f0044180403580220b7a011c011004500660088070802b03a421e40138b1e15fa008c011002a12c425a8012802b005401f804102e9005600c849d003200442568015026e011440640158022006425684b5094205a409b8015006a005418d8d84806b28544024019824a00540089165027204dc18b8019101a181414591f70b1e201421488148033459409c8125006a122c18b80150032010a01ad165062e00d4022c303060a1f143cd8fc500870c1c43b4035802a00663028f2e802b001c1e4801100ae005400c805900b600d424586d31e261f8407c836b118e0bbc87c8198806b004401a84b1002712b40094035919e0044022803f008201e4139817510fe04945438841084612244308d9f07ee36d200bc56d0185004e02280410c01004600880350096005c02a8045008600fc02c80c90026014412a80d5000a09140ef837d0f2e38c403d879a80a3004401a804b0192005c0098051016d01ee24e827280a311fc0288045007e210443f8e71091e10241fc886080a311fc3188045008601ec02891010a161b440b3407b88fe180c183807b1cda203203dc5651c5e373c022803f091e1024402832722c90146022803f106221a47388e31091e10244274013802e004c03d848b08fe233c41e8877013e090c028409f808a010c01f8de706fa22a442e860301b901ee0098017007e01e40228043020a396c41e856700a2090c6f3837d046e22a442e83170c8610543be8d990e060c948a840518b1e011401f805110ba0fe41b1848f0e8a37148108e750ff636f4454405184a201ec028848f10ee0c5c2184013802e0154009801900b2016c12a809f01aa001412281df0f62122c789836908f5041606a8e5b119d035602a805904aa1ed412280048193122400880b79496132203dc49904a1005e03d88b100aa01140218017007e016403c848b0da6396c78987cf04aa1e9c0d28889032633f468283f106fa214a03dc8b700f6214c1288499156621b203dc8b70c0a011401f83f9093a40bc4364051808a00fc06490f0809700440844035808a00fc0258141006a09c40649185051100d60a0804b0b5a004402b8045008600d400a8019007e010402d8079028e15e48b781971bba03e4765836b18ba045c64a8d791a3235dc63b8cf51aea02dc1c480d5020a06040e2834b00a219c420e86630dba0f341ae83cf00f60de47958896822f051c0cb8579008a00fc0648117230a201418d8860828f00fc022823b10b9050602584050192045c008803f00f201140e481cd07d6050440e81470636069a0e6c04b0022011401f83f9094600fc03c804503920fe4247849d2346049409b8667044e07ac0e6880d104a292c718852310010736310831b10fe1ed418c83b508de15cc3ff871f22d2089445641c99af20fc46bb410980ae016c2518108832f377402c805b0b4214bc1ec404b8022012c247805700b6042623384c68097004402c805b0212012c0cb81a70b42072442e83d91bba14ba0e4c1090096065c0d380110282051e45f8611028e1fea0d3c8cf028221820cbc045002200fc084804b066621841fc8169007e00444308045185e139c4638621008601042ff819710fe39c4420852308be069c5e58c971a3632b422b86ab05521c4a0d3c03f002201e402083f11932371c6574197808a00fc430849d07f1051e01f807900ae011402c829b05da0b5c175404b82120044022803f04a246141e1804b095229544208e7110fd012e01f8045230a0f0c02582510a16295402c805b028e37741b685a10a5d051e25488ce82130044084831714aa00fc022804b0a1646141e18147032e22fc4398e711071065e3808f7082cf22fc5598872828f00fc022804b0b3a051c021805900b6377429785090bae18da084c317002204240a088591ee21de4716863b091a12144148e5510890506008803f00f201140a083f10916367a0a0c05700b6119c0d38da68213004401f8079062e010c020805900b6)) (q (ReplayFast.packedGroup 6 0xc1c18889f9034625ba078c4af01321c84067847f153611fc06784ab0122122425684af091e128c0ea8a4314da11842e08eb315161dbc80a871502ca2a42067c47f091212b425584af091e03c407e809103aa18140678a3f08c2185c67040cf9d661da46e28e1d1cea29a42e080ce81fb03c404c84ab095a12bc23f848b0122393c33391b3142103c607880f3895e12ac0ea809081e32acc24584890132123c074c2170c0a285486d8e4f06362812066c52919cd016e066805a806b027401a40d78c4e1a3a05ec0fb040502ce18e813e80fb18c403e40af8c4e4032008caad00222a7204dc57b07bd00d62c4803507423c7a046c92f120a3f2434e408b8122130a03dc1e309d643a40eb4077818205fa024c58f0b222a0a014c07b03ea1624272821d0136068400c401788b23f246de820106ae4442008c017001200a41d480110dae2692014c009002e136c0038328802300940088311235d009607e80b2802f005c00480071c35005e00b80fd002e0c440ff8017157a381c2668625157e0a8c4f44017802e25840ff8e0706e9005e00b86250052009412288e304b6133403b893a804b002400b8029004a01244d2808b0872001c5d289a3000a39ac2d3832d12f628ec8a6408b899a18944d180778a2a208a024c0170052012417884db099a189449d85b10a2a40342fe8931000e3f246de8005073e43f2024c009002e136c0c98489000e27fa014c303133d009617882e2802f0c1c01982f10225002603b802906ba0024012801700921104223856d0c4a022c30a8278811700940198abf062201da024c1f900660d742b683b30a161334312870b0e0a1b9439786ef1db21c643b78f791ee6152c2be9189031a0224092821b1e02373412b85e504d61b0411585030092143430589e280933acc55b401780ee00940198017062228c2014c02500ee00cc0244017804a01dc04680170e0a022c03b82830bb1005e03b8009004a022c04683b30e32137c0c784dd0052096c10384cd0c4a39548c486c1024e04a40578451089619ec00b84410e161bbc7b9830b017a41ec4668660815f00cc012408b80ee096c2668625015e022c36040af804a01dc3948f790119022e03b802501160236019830b14c1022e4f8844b07d1019e0c9814504f61cc409286f10e121112012c00900ee0094188893d127614543a18936804b0c3c03b4009804a00242b1807700ce1ca43b4873b122600cc3198a6080cf009403b84cd0c4a297c03389f904b637fa033c08b00ce2982045c033061e244a033c21f1cda244a012c00900ee133431283b306fe0d74802810f0eda3b7c39487310e321c248c485d900ea03c4230844908960d34360825b04ba23148074009801201dc012804986222982012ca5b0af2001c365400980ee1db439887090bb203c480287290e32462403a835d0222043c76f83b300ce104c1c9845f091e02f4012856d099a1894024808d062a02bc46680091d5e1a9404540af800e12fa046c76d0e621c242ec80f1200a1ca438c918900ea044476f83b300ce0e4c05e802520f61a0433e86750d4622d43a188cd061604aa024c0770eda1cc438485d901e240143948719231201d41ae810f1dbe0ecc0338393017a00942b684cd0c4a012400486a5011a41ec34086870dbe107c1f983ef025619bc1a681f10cc9023631284cd07660d742b69005021e01dc033876d0e521cc476f83930e121c648c480750bb203c402480090d4a06440e18413091e136c10383150356022c046866f0b1602bc67b848b009902be0578fff1506050453e408da31207bc095408b8e3246241d9862501d1002605e80250dce1a0c20f808b07e60fbc337834d03da002203bc4cd0c4a25bc1d9856d028e123c03b90050eda3b7c03380bd0e521cc422f839308261c6438491890bb2044403a80d703e61a4434a86a30dce1a0c045808d083e03a61f9812b03de19ba046c5ad011901de4b780770ee215b475980e9134901de2b6835d07661cbc3778f7907a63dcc0e780bd072a057403b82911f8203ca0aec35d0ada1bbc7b983b307a602f43978f79028e1f6c3ef84cd077606cc1f9841f1d5e1bf45e681110e0a1c64236821320f504461ae85d9022211020a3c56d06ba0ecc3ed87df099a3954087877713e21c7c38e866b0a16073c1cb86ef0dca1dcc1e98f730bb2104c05e81110ce21ac407983bb0366162c4cf81411e5226920a0c0070af21722079c18305220652074c35d0766122c00380e9091e39543bb871f08be1bbc8d284c881d3130c262845f0826005a06dcfc30a9e17d204cc4ab0109025e2878511142d01868b58eff0ca101760fb91a08067161c019848b1f8500ce73680330916001c72d403380c2017404b8a0f0926017404b858700c2283c8af8a19006602644fa80f31ca9026602e809700c2283c019858f1f56280c1da80db1c91025e02e80838606011a035c9ef0606259202ec05d00c33c5c1ea405d8066161c8af805d051e01ac181803300c2457c2858511084e020c18e8fc91359020e03580330b1e118414a406b806601848af895705ee251c147850b1f920cf2030c515051d01762fd858f040e01742b1851500c2255416c81f51fe23f7480c406186360c0c787833f12c50176504830312f900ce3a1848b1f8a435479985dd1ec601ac019848b1cb6124c00340338e86) (ReplayFast.packedGroup 6 0x23c446e8263015618f42b0812b002e07644968e108057197406190d7001a00ac019831b223a100a015c0330cba030c86b800d0bf6188c31484030aea145401580ab21ee18f42a5805104c600dc2e9840111f21d043a48017065a123c1498427023e23ea028c05122da2392028c2d7063a06a2015c65d0186435c006840300a600ac18e8e6f00a1014e727800d0bf6234c16c8297085606c468687610eb20c5c24787391b8a018c213820100a5018e27c80539c3a23ea028c03311c900ae7f181890351003673783050cba014c006802b13620c747b8877b0dd2067a015c99b09262832006c41b00c60c5c17e830500a60034187893e801b197406180ab21a2018c0298305062e09142c782070bf6188c32e802b22be1d843be81130e8201442668515021e408c2a5800d059a37c4111874904ae23ba028ce1d1d0626a402881ca805715a4122858f00a61c0c2db85150056044a031c24500a619740618fe321ae044a029c06304c6393c02982070cba030c196830500ee12840568fc3084a2ae4088916280ef18a400b8427140224cc73a877d0e721d2c096809680c7393c029865d00c60c144ad406380c6393c029820705b23b34184865d142e023c2858076811f0b642c985fb085618bc3ac899b1b8a0d445064077865a19747058187140224cc17440639c9e014c32e85fb00c6264c4ad86130b4a080418d843712ea06ec708406385b20c0c2138fc90402142c50089330b2e18ba029c65d0186435c2b485fb00a6098c0318515001a10043a440639c9e014c314806280eb0c140944063860a018c18b80170252109c00687490e8a1cdc6e2808f045e1d041b881ad091e05b470e89fc80c70c142b482450bf604a42ca40539c9e014c03182450b1e17ec08782cd02a9018e187806280a7014c0318515060a0a3c4aa4063860a255a029c569048a163c2fd82d9060604a480c403d8bf6163c28a869704ee1b84397848f0e920efa01dc49d01b500de19190d28057197406190d68043246c371891c8033006425780048033006425d8004803305a4010847f091612240b385ad01da00640a6814f02c2057c05c8037005642e42048053000e00f46608bfd185600ec750403d999e3a8401e803b0672303201ec339186500ee189803c806f149c65d402b805633045fe8c2b216232da015cf9900561b7c357817f022a0434633402b883e0ce409f4019804202140b3848b091216b403a8093217202d408a802b194a160403b83930d5a006437386ed084100ae23f8021010a04040498f7500ea059c2d68489217202d407f802b171234d401b818501f210fc632403785820aec15c402b88fe0084042809300ea059c2d68489217202d408a848b01820e4c0bf86a90d5a2f34373841f07d60064015816b006e00ec16186131f9a0854730403b82023dd40c28220806f2e0c0318ad0805703042d6817f0d5a1b9c20f83eb01fe03440bc82b505820afc0158fcd036e0a9a015c0c11d6e09fc0e390c100561c9a00cc0c10b5a05fc35686e7083e0fac85c80ff02a202fc0bc82b505820af415f86770032071c0158c3507ea34e2015c0c102fe1ab401590c1006e00ec6184019873e44447e683571ea206dc0f3801901ea194c7d840bf82d63eb4062857d23ea167c09385cc816b352c6a280bf1a6e329c7cc80b5083e0fd407140b58dfa1b7c5e686af00c605fc608810d02a2319a049c0750042059c2d68093016a352c6a28ca71a7e0fbc1c4841f0df61a242e780e3987605ac19c8d2e816b008404280750126059c07685ad022a05fc35386ad0d461b9c05a8d47195235041c9841f0842074c0b58d3101d2038c18d800681d3122c244800707d638c407440b5804201d4049811502fe1ab4373802102ce16b405a8393083e0fbc029816b067234aa05ac4491a79024e06080b502d6149a03ac48902ce16b46608cbd00ea32dc85c8449197101d66508cbb00ea05440018bfc80eb10fc62a4021891612240b38169010a0a6c38885ad029a053c09b810b017205f413a8211040e086c29d8021030205fc35386a90d322f3403a8c8717f2024c6414075a11201d20c0ccbd18aa10fc65b417d8172042c0be8c7d0cf231520bec17f0d5a1b9c0be8c8b190e32241c98421083e145c1f790b9190905f633c807598ce1134634400380ea000a0b4c4b90009014e137871b00a5059e061800482c71824130415d876625cc5434147863a0b5c345414584b61d4a079c09d05ce472c0794135826a4732053c2672246066c11181db014d01e608b91cb0b12027402a805d00f105061668343068104fe8d68c32817b02f46488c930892323a098c3410672347a095c50b1f92388a094c50b06b2021a093c1dd054d044e093811313b20c1c18989ad223e100a093c94706222764019830f0805044e0198403060a39bc4d6411183ca0f02087c5150a3101c67a380711e7102de05b8e5281fb1dbc3bd8f208043008484940f387ba0bb2078c131041e098c857409181221322004c009149903b62648099098d033e25b80908133026410680ed019e122c25784ab08fe024455f848f153a12245308e550e3a1ba425680f1202a2adc2fe80f3134a01346e440f38aee123c5308e550e3a1ba437280ab0c9503c62478a9d19ba2ab2076c0f3019e12bc04c872101e212242478e711472409c0be80ed149a)))) (q (q (ReplayFast.packedGroup 6 0x305c04a81d102b501160b78103060e00b400c814700fa0d0c66a8b5703ea0cb41198045033a13cc1ae8cd880e309340a3404f8432339200cc335066e0ce418b80a7028e104403e8307003201240038005199a339404c8489005a3acc54387710ede049437786e502f205dc22280c7023601c200cc335066e0ce40538147082201f4183831d003209340b78ccd0492013c04bcab3141d013e0b78b57012e109c2d280170192013c07989b102263b6c016409789ea025c7a38dd11e71025e27a80970199006600c8cbe80e301c450e40a7828e01f4021913b014d006e13185fb0ede006c200414788220c4c1838907028e0acc7c788fb205623e20a3c307062610444838ab3049d01f6183831100fa052401683b3028e07a420889af004905260a484111dcd0526019814703d21594183831100fa3eac7178952828f00cc1838311028e39ec4a84147828e0094183831100fa38c44a980d30075051e183831100fa287c2d4814912a6452c0d340d7899a035a077c2d5218102be39180ef22d502062f28137231901f603e8954805b00b405781a7035227e2016c0af056627ac0d389f913ea38743bd8715005a27cc0a389a70102455c0d5c165084d06a624b82b313d502be0d389f913da124c4f680af034e27e479689f4805b069c4fc80af156627b415980af034e27e44f5802d1c39051e0d389f9015e051c1598ab313d9051e0d389f913d6165c0d389f90102051c4fa41a7834e0f6c4f641a78946069c2cd91b7143e16a479189eb084e12441bb835b070636820d3c0af13e604bc2b281e113d501260768049060e284a024c417062203b2000c5bd0b7e0002004c009009100460048010811b002404640a580120292012c00900490696004869a83470024123404d801201320d0c0090c71067e00486a0833700242e54199801213c205dc0090175065e0049154832b0024767419380123a7a0c8c0091d4105be004816e831f0024466418980122ab20c3c0091191061600489b4830700244e94181801228120bfc00912f105f60048aa882db002449c416b801229720b4c00914fd059e0048a2c82c300244af415f80122a620a9c009142105360048a8e828300244ce413f80122722098c00913d104b600489e48257002455f4129801228c2093c009156d047e00489e0822b002453d411180122a0a087c00914c104360048abc8217002449e4109801228a2080c00914d503b60048a9c81d3002454a40e380122aba06dc00913490356004898481a300244cb40c5801228da061c00914b102fe0048a40817300244df40b5801225b2057c00913ed024e0048a52811f002448840838012247a03bc009122d01d6004890480e70024497406b801224d2033c0091511018e0048a7480b709a4829805b0ccd014e00491b280a300247c8403d861600ee023803d082200ea01ec009007a257c55983910012257c7c782b312a240ac4a9403d8012011c35082f715660e4401e8f8f128100f600480470d420bdc81582b3128500ee4b082f5129d00de01e88e90076104447b803711e23a0c15988ea807b00ec2088e1d11ed00ee3bc8669001223d401b8df311e100de004841111ee23d401b859711d210a455984a511d500de004841111ee23d455988eb006e239c1de8153060e239201bc009082223dc47a8037205623a201bd0631baa23aa019c009042100be1bb8a688057050409840218bfa02ba00dc50b0a1e021a006c6231b8a3cf43604009858a1d0c0068e1b091600cc004802b0992131410284a100ca0bcc017801a801339bc019848b230e00ac006915f0042122c70d8e57001200dc6c94009882600ec2ba8008807727cc1818968806f0d741508403048a001473590ff1ade36dc0e0807502250026004806b006e0c6c0358fdb010500de4a888f9007a27d2017c12101a900860068e87004239bc509800d0da6261c019830912410086737800d1d0e00ac01085970b1e00bc01b8303130100be006848b23f227ec181897080430034369803b0636457c3a180830bf638443bd86e9005e00cc02885fb08560c240104051860a236201dc02b006f00bc4aa830f006623f2017c00d1d0d00ae369800d800e00ac18280370cba030c0068473005639bc86b8a190076011c8008427005e27d419590f6805f1974061800d005639bc86b8a190076011c033802e80771974061800d08e600ac73790d7143200dc122858f1b4a27d40949182806f1974061800d08e600ac737858f061e011c7e18da5006e45143be87031c1e0c142098073094202b455c4037860a26ca017c02b001a1974061802f026e0994168402f8cba0034239802b048a00cc06190d70aea0c145078f8f021201cc5018605092e004a015c00d006600bc4798e4f12060c0c00680330cba11cc01788f31c9e240c18d802b121e030c023803b0daa2472017c0330cba030c86b8403099a00342398623228a181c3bd802f008e3f0c2a8828d04be240a017c65d001a11cc8a2877b0c0e00cc06190d7005e100a015c0330cba030c86b8403001a11cc3118da5008e00ac479846b228900ae00680331b4a011c727830312050036019802b0cba030c00680371202435c2018e4f11e2014446e80530ef639144cd84931235014e2fd802f8c4600ba028d16d120100de32e800d0056030c86b84030bf618a417a831b0606) (q (ReplayFast.packedGroup 6 0x29400240138b1e4514740818280133a040a94005801e005c00f808b094202442478005001205b4041807708c20a3c78880750a160bc40464009882609142b486050025001600b80910826003c208808b09420024247801f031e061c085812b0092013408882451c1e17fc67083b5000a1d243a281170dd21bcc0e1811d00ae03ba00bc45f015a01d4178831b006601e45d98017001e0c1401b4017801e005c039801f001e014a039c31b0b1e1814708877b0e2a01cc18290950926059400685a700ed01ce182807280eb163c00784111cde01d400f8153212a124c74082ad001a1dec1b885a70e2a36f40d58180815b003c20880ad1cde04a2056c411001e0c140854093832204442488048811f169c042d0950019017e88f80791ef9015e1da8372805b10440cd8411001a015c208832d003e03b40068125026600b408884a1228e02dc00380ff019e478a016c3b3005a124402f8e4108dd015e196801f01da4524088802d0922017c77686f4805b0dc41bb8dbd024d0036007800d0822043a006c00f0c0a02ec05c801f017e124c047832d02d600b43a0800d0ef602d438a86e904c61174056906a805b02ec05c832d011e07d400f80bf092602f431f80d3010a03940628fd5035a015c27e8092801b05ac05e802d04b602ec05c832d011e07d400f80bf09261814311858f0e8200342e2877b0e8a024c0a28537222d023e04780bd060a00b205ec0bb1c9e02e205dc63f05360684736808f061e45b405a407b80f60362038c12500e102ce8b580610eb2371470e80d30201015e1b881a106ee36f4049401f893a006e02b81fd003e11fc1e3801b056618b409c8f6308ea05dc0ba85dd0bda178c19682350502062c1c280bb1fa202cc07c80e1017902ce89180b2817b03dc01d80bc817704e423f8156803704e423f801b00de055a056c50b1e8e02ea03ac079025201d40c98245014a001466a8343015a356203cc00f064e01e41998107062e0cb40c2902d0ef61ba43b38166820f0c9c0944079860a01e40078106806f00dc083c2f502d902ce09c849d1f1e05d47d6847f02b101e61968036807b159c303831d1c261dec366877d0e06163c1a281070b7216541ca84190166430201dc1971cde00ec16c81c1007a26ca00cc079003100fe01f80188003000400c409b8136006202dc05b0031022e2d6808a812316b404840a981520062067c5ad019d0416082801881a7034c00c405580aa0062097c1d50031047e33f80188237120400c41178b5a458a08ac5b3003104362768018821337f400c41039cca006207dc523003103ce8fc801881d3337c00c40e5a3ea0062071c23f003103368bc80188193207c00c40c79cf60062061ce79003102b62d6852a814f149400c40a58b5a05ba051c5bd003102862cf8018813f167400c40978b320062043c577003102161268018810310a400c407d8ba2006203cc0e51cf200ca038c4950be101ae244807880ab167413e4043801e066200cc00f0032010c09c80e88087010c02a849300d5010e02a804300d704bc08640438032049403881090636010c074830500d601542398f710ef238b423783b31f56030a038c1370031015600c8125022a01c4086849700aa0f9c074405580aa050c00c4071a2a6015608a8019024a042402180e909220ed4237866b0efe38f4208810c808704e400cc055023e010c00c810c8087015408f832d2292010c30281150b2e125c324877b0e2a01c403e404380aa0c6c021407d9c7e11ca038c055023e0dc41bb8dbd01c5015602a8071021a02040b790e480e301c4074849300aa183409b820b064e3d4c74c81150282095c2f28597050a0ed4167831d0efa1dec37b86cd13ba0abc0d680fb02e602841fe837106ee45ec07140718dd6015614d80a4807f10bc24484c922f200fa027c0db033e0582022c0db01aa10c405a4043823e38ec08440238c26140200dc13908fe3d8c21d804302aa44cc7e88156803305bc390400f9cde0064053814708220c1c0078045003603cc01685711d66013c3b8876f0ed2025c37786e50dd21c646e2802300920f8c14289aa8047123c01686bf004626a48c4813d024a117c04283d68047123c24a8007136e04f422f835a80370c1c03e8411028e029c00c800f008a008c244802d0036013e2b8804f00e1006e0538307082201f40a38019001e01140118489005a3acc3b48dc5012e006c02489fb0bf63fa200dc7691b8a1c643b786e50ee21bbc2b8826300aa38d4825801b092a109c499881f13f901568c49073024a111450e4023859a01540168023010e025e5078a2f092a280a02ac117047a027402a91e10761021e2b8802300e3283c8138a0280473acc3b786e90dca1dc43778571009e123c0118e350bf6372c043402380460122027c5711ece39c40244045860e051c7d5802d001e0b342088eb30ede1ba428d8307014e051c7d5802d1d661dbc374800f059a2acc8b58a0e804715c40ae400f801e029c1838045012e003c02285fb060e051c09a807d04520064027816f0afa39ec01685711d6638d43b88769084e37142cc8e110a7e165c0fa824d1f963b6479289fd004610a4056837b013d013e007804e808b001c027400f828e01f40078045097204ec0424045820601c4007c4890032051c208807d062605bc0078103008a35641188c410146) (ReplayFast.packedGroup 5 0x338c0008e4b0e3a1ba4001800d1ce21ddc00380b302f9000e00984b30972001409184bd0036119c1d18069215e38040558ce3000232c45f18263059a117c1d380e3013a00542fc82b71dee187c02840019b5203045f18d910536000c3558c2319360464073809b0001005600a80f48027001409190bb004201a403290f908ce02a403e83a3007e0bb4006801308f6028402d832d1f5a094a009c12308ce0e8c00290bb21f201f42f480ab021a019401f801f001a104403484ab00aa004c0a8801d01e100860028123217601a403290f908ce104403e83a30bd200fc006801f004211ec03f809503a2052c0784021801a0e8c04c814f00aa004e0098017801e024a009cd95184e0f446d64009808e0c0c0b34005800a003c004801300be00b489b8589013a472c244813300ba00d4014401388220024007801f000a036c00885831cda04a4016809d1f5612240cd812b0026049c0df8dbd0c260a0489a4013899e14440104009800a39b401280050822003c0048161003e0c6c30280d50926005c02240098026001400780090636007c01586051c261dec01c800d008244dc01b813301ae01ac0c140398c0a159c2ca850b1e8e00dc787815e80570c6c0158039003e163c0c8864708621dec0068041226e018c09980d700d604fa004c58f003e054c0048493212a1de40068e2d226e3eac0929199030100e61da84951bd210c43bc80cb0019009600f8005004a18ac00780390606054a01cc303001e023c01280050c5628540c0402b9f560212012c025000a003c736802786060612012c2750b1e004c002800f228a181c18e82cf04b21dec3c0871706061b1c3368039004e0d2401e800d00b2007c0a980179f5644dc038804280270094208801f032a005c0028e6d03ea004c121800f005606140a98161228a181c12c877b0ef21d447a286cd084e27742d281ad23d208e48f781710302029424a8bea8057004c00780170606067a012c411000a39b40098024802f10440028e6d0026003c00b81290606036a00bc01f000a07d4121832d1faa10347368013001e005c18181530302110c213401781aa05fc22180d08027003c002824300be00ac00b877b0096007c009404b800a07d4121832d081a003c02f802b002e1dec2c7801f0c0a0644320402b9afe00b200bc0050486005c374800f003e098c02581f51afe0cb4006802b1faa42541668037029a3c0c0af4017800a017c121800f1afe00b402f800f0326181470987791c5a1df437786230dc200148ca8d7f001a194401b84cd06ba3de43a9818d04ae086c107814b00de02241c38017094209b201bc01f00cd005e00f8100800b))) (q (q (ReplayFast.packedGroup 4 0x2c00b8371012e029c01140118cee0042016c411012500ae208804e80231044008402988220132012c411033500862088ba0803b10440c4401b882204c200cc4110255005e2088126802b10440884013882203b2001c0050006122407983b9000a02042598e528007000c00a82b30026003200ac3a300da0014040809f002a12840754015800a000400a84b3022a0424064875c802b001424480c3020601ec00c4003856600140018489001a034c009c4110026066c09580b10261004e302801480070acc002808107d6000408d800d002618140018015802a057c0968493063a436a00ac0151cde01840d14015800a00ec16b80ab0306411432881130e3a021c3834013800a1044003812b030e063c6b78dab1b260b6c16e838d1d5e03046724003800a034a000c00500d242bc06981230026119c1d18005217601a470080ab021a12cc00d84b9097a287c000811f013600340018007012636441ae806700c6037c0be40038036003450f8eb300061da46c88e711b8a170c70e80488003048c0099043217601a400290af0146008c259801b0972287c166845f0006366c00080490c0a00540178a8c802b00c43ac86e91b8a03f430781008007287c00b40018246004c23383a3000a42ec0348e010156043485784b3003612e425e82cd08be) (ReplayFast.packedGroup 3 0x2ba008c0050002165c082810080170c140a940079ea6068a001c00f000239bc001800b0c0a03740034003800a020425080d300060c7a005ce6f001e000413a801105361814016800b0c8a1b640b4877b0e0a118438a817b0e4500460008aa30349002e5518000800f0c6c0c040018002009400c801b22da0082000c01f000a001c011800108be000c00a802d0016122406684670242004c2858477002e029c0084013800a03a2005c023000600b400c85ff002a117c009800d0eee002c00e4023800a001c07d8029000e00bc00c85ff002600343bb8023003900be002812f0059008e002800b025e0052005c00502c6)) (q (ReplayFast.packedGroup 2 0x165c24a8e268013000c181804701aa001c000831b000a00042fd80d323ee05fa003c0031cde068c0038009000200ac0138e450ef61ba423082d2800f124c0004003801e000c00880830016393c00780030022020c0058137000d004600780010006057c2fd8e6d0346054c131831b002238443bd86e50dd2) (ReplayFast.packedGroup 1 0x1f001e39bc00280030066031c0048167000217ec0a98007001a001400080d30302))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24603 : (runProg 6 (evenMask 217) (s24603,get4 s24603 0) p24603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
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
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h42 h43 h46 h58 h64 h78 h79 h87 h96 h106 h107 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u112 (R u79 (R u78 Z788 78) 79) 112)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u41 := (R u57 (R u43 (R u42 Z2086 42) 43) 57)
  have good : Claims4 f s24603 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4376,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5538,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2010,Z6795,Z2010,Z2010⟩,(R u57 Z3003 57)⟩,⟨⟨(R u65 Z207 65),Z4673,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1302,(R Z5751 u124 124),Z1302,Z1302⟩,⟨Z2382,(R Z7226 u64 64),Z2382,Z2382⟩,Z3375⟩,⟨⟨(R u79 Z531 79),Z5111,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1499,(R Z6110 u80 80),Z1499,Z1499⟩,⟨Z2660,(R Z7553 u46 46),Z2660,Z2660⟩,Z3692⟩,⟨⟨(R u1 Z814 1),Z5393,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u107 107),Z6462,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2785 117),(R Z7790 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4418,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1126 u94 94),(R Z5578 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2056 u48 48),(R Z6874 u46 46),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z281,(R Z4698 u124 124),Z281,Z281⟩,⟨Z1346,Z5855,Z1346,Z1346⟩,⟨(R u112 (R u79 Z2436 79) 112),(R Z7295 u80 80),(R u112 (R u79 Z2436 79) 112),(R u112 (R u79 Z2436 79) 112)⟩,Z3428⟩,⟨⟨(R u68 Z587 68),Z5171,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u87 Z1590 87),Z6182,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2690,Z7635,Z2690,Z2690⟩,Z3739⟩,⟨⟨Z901,(R Z5415 u124 124),Z901,Z901⟩,⟨(R u68 Z1857 68),(R Z6529 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2843 117),(R Z7831 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4172⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4512,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1181 87),Z5685,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58),(R Z6991 u64 64),(R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58),(R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z352 4),(R Z4725 u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1386,Z5923,Z1386,Z1386⟩,⟨(R u112 (R Z2502 u80 80) 112),(R Z7431 u80 80),(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩,Z3517⟩,⟨⟨(R u78 Z634 78),Z5315,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z6298 u80 80),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R u53 Z2729 53),Z7670,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3806⟩,⟨⟨Z967,Z5453,Z967,Z967⟩,⟨(R u117 Z1909 117),(R Z6626 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2902,Z4272⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4552,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1256,Z5707,Z1256,Z1256⟩,⟨(R u43 (R u42 Z2245 42) 43),(R Z7091 u46 46),(R u43 (R u42 Z2245 42) 43),(R u43 (R u42 Z2245 42) 43)⟩,Z3317⟩,⟨⟨(R u65 Z421 65),Z5086,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1422,(R Z6026 u64 64),Z1422,Z1422⟩,⟨(R Z2581 u58 58),(R (R Z7482 u64 64) u80 80),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3633⟩,⟨⟨(R u79 Z743 79),Z5339,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1739,Z6374,Z1739,Z1739⟩,⟨Z2753,Z7715,Z2753,Z2753⟩,Z3862⟩,⟨⟨(R u68 Z1010 68),Z5504,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1972,(R Z6690 u46 46),Z1972,Z1972⟩,(R u121 Z2936 121),Z4312⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4390,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u30 Z1081 30),Z5560,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2025,Z6803,Z2025,Z2025⟩,(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨Z228,Z4680,Z228,Z228⟩,⟨Z1328,Z5826,Z1328,Z1328⟩,⟨(R u112 (R u78 Z2389 78) 112),Z7233,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3382⟩,⟨⟨(R u4 Z554 4),Z5127,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u30 Z1505 30),Z6126,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2665,Z7558,Z2665,Z2665⟩,Z3710⟩,⟨⟨(R u65 Z843 65),Z5403,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1825 4),Z6472,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2789 117),Z7800,(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z3962 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4472,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z1158 87),Z5582,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u112 Z2064 112),(R Z6916 u64 64),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z4704,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨Z1355,(R Z5860 u124 124),Z1355,Z1355⟩,⟨(R u79 Z2447 79),Z7340,(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3470⟩,⟨⟨Z619,Z5181,Z619,Z619⟩,⟨(R u87 Z1594 87),Z6214,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R Z2713 u124 124),(R Z7642 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3775⟩,⟨⟨Z914,Z5420,Z914,Z914⟩,⟨(R u68 Z1863 68),Z6574,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7837 u46 46),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩,(R Z4177 u124 124)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4532,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u87 Z1209 87),(R Z5695 u124 124),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u43 Z2194 43),(R Z7021 u64 64),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3237⟩,⟨⟨(R u68 Z367 68),Z4729,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1391,(R Z5970 u80 80),Z1391,Z1391⟩,⟨(R u112 (R Z2506 u80 80) 112),(R (R Z7440 u46 46) u80 80),(R u112 (R Z2506 u80 80) 112),(R u112 (R Z2506 u80 80) 112)⟩,Z3570⟩,⟨⟨(R u79 Z641 79),Z5322,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z6318 u80 80),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u53 Z2736 53),(R Z7677 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3828⟩,⟨⟨(R u4 Z978 4),Z5462,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1917 117),Z6646,(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2906,Z4293⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4632,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1271 121),(R Z5729 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2316 u41 41) u46 46),Z7115,(R (R Z2316 u41 41) u46 46),(R (R Z2316 u41 41) u46 46)⟩,Z3331⟩,⟨⟨(R u65 Z430 65),Z5091,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1443 u96 96) u124 124),Z6046,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R Z2585 u58 58),(R Z7500 u64 64),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3651⟩,⟨⟨(R u79 Z747 79),Z5359,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1761,Z6406,Z1761,Z1761⟩,⟨(R u53 Z2757 53),Z7724,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3873⟩,⟨⟨(R u68 Z1016 68),Z5508,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1976,(R (R Z6698 u46 46) u64 64),Z1976,Z1976⟩,(R u121 Z2942 121),Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4400,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u30 Z1090 30),Z5564,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2029,Z6824,Z2029,Z2029⟩,(R u121 Z3038 121)⟩,⟨⟨(R Z253 u14 14),Z4686,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R Z1336 u94 94),Z5831,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u43 Z2412 43),Z7243,(R u43 Z2412 43),(R u43 Z2412 43)⟩,Z3412⟩,⟨⟨(R u4 Z561 4),Z5136,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z6150,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2671,Z7567,Z2671,Z2671⟩,Z3716⟩,⟨⟨Z879,Z5407,Z879,Z879⟩,⟨(R u4 Z1834 4),(R Z6490 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2809 53),(R Z7812 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4134⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4496,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z1163 87),Z5586,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u112 Z2071 112),Z6959,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3158⟩,⟨⟨(R u4 Z335 4),Z4716,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1370,Z5865,Z1370,Z1370⟩,⟨(R u112 Z2485 112),(R Z7392 u46 46),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3489⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z5186,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u79 Z1598 79),(R Z6234 u80 80),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2717 u124 124),Z7657,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3782⟩,⟨⟨(R Z940 u23 23),Z5427,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u53 Z1874 53),(R Z6598 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2866,(R Z7843 u46 46),Z2866,Z2866⟩,Z4184⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4538,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1218 87),(R Z5699 u124 124),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u43 Z2206 43),(R Z7038 u80 80),(R u43 Z2206 43),(R u43 Z2206 43)⟩,Z3260⟩,⟨⟨(R Z384 u80 80),Z5073,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1396,Z5984,Z1396,Z1396⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7456 u80 80),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3591⟩,⟨⟨(R u78 Z696 78),Z5328,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1692 65),(R (R Z6334 u46 46) u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2741 117),(R Z7686 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3835⟩,⟨⟨(R u4 Z987 4),(R Z5485 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1937,(R Z6658 u46 46),Z1937,Z1937⟩,Z2910,(R Z4301 u124 124)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4638 u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1279 121),Z5739,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2342,(R Z7124 u46 46),Z2342,Z2342⟩,Z3351⟩,⟨⟨(R u42 Z450 42),Z5098,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1447,Z6070,Z1447,Z1447⟩,⟨Z2609,Z7517,Z2609,Z2609⟩,Z3677⟩,⟨⟨(R u79 Z751 79),Z5365,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,Z6430,Z1765,Z1765⟩,⟨(R u53 Z2761 53),(R Z7731 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3877⟩,⟨⟨(R u53 Z1041 53),Z5527,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1984,(R Z6712 u64 64),Z1984,Z1984⟩,(R u121 Z2977 121),Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4412 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1118,(R Z5574 u124 124),Z1118,Z1118⟩,⟨Z2046,Z6858,Z2046,Z2046⟩,Z3072⟩,⟨⟨(R u78 Z268 78),Z4693,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1340 u94 94),(R Z5835 u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u112 Z2429 112),(R Z7282 u64 64),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3422⟩,⟨⟨(R u68 Z574 68),Z5166,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1554 32),(R Z6166 u64 64),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2680,(R Z7604 u64 64),Z2680,Z2680⟩,Z3733⟩,⟨⟨Z888,Z5411,Z888,Z888⟩,⟨(R u68 Z1848 68),Z6513,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2833 117),(R Z7822 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z4158⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4504 u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z1177 87),Z5662,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u121 Z2126 121),Z6976,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u4 Z345 4),(R Z4721 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1375,(R Z5869 u124 124),Z1375,Z1375⟩,⟨(R u112 Z2492 112),(R Z7427 u80 80),(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3498⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z5190 u124 124),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z6262,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u53 Z2724 53),Z7664,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3789⟩,⟨⟨(R u87 Z954 87),Z5446,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u117 Z1900 117),Z6610,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2883 u64 64),(R Z7852 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4256⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4544 u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1239 57),Z5703,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u43 (R Z2212 u41 41) 43),(R (R Z7078 u46 46) u80 80),(R u43 (R Z2212 u41 41) 43),(R u43 (R Z2212 u41 41) 43)⟩,(R u112 Z3293 112)⟩,⟨⟨(R u1 Z398 1),Z5080,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1407 32),Z6006,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7467 u64 64) u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3619⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z5335,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R u65 Z1703 65),Z6350,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2747 117),(R Z7704 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3858⟩,⟨⟨(R u68 Z1002 68),Z5497,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1949 u46 46),(R Z6674 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z2931 121),Z4308⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4645,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u30 Z1294 30),(R Z5747 u124 124),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2347,(R Z7167 u46 46),Z2347,Z2347⟩,Z3357⟩,⟨⟨(R Z490 u106 106),Z5103,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1495 u94 94),(R Z6086 u46 46),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2634,Z7543,Z2634,Z2634⟩,Z3686⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z5371,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨Z1788,(R Z6446 u64 64),Z1788,Z1788⟩,⟨(R u117 Z2781 117),(R Z7786 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3882⟩,⟨⟨(R u117 Z1058 117),Z5531,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1998,Z6752,Z1998,Z1998⟩,Z2999,Z4362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4378,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1067 117),(R Z5539 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2016,Z6798,Z2016,Z2016⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z208 65),Z4674,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u30 Z1305 30),Z5752,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u78 Z2383 78),Z7230,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3376⟩,⟨⟨(R Z543 u107 107),(R Z5112 u124 124),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z6114,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2661,Z7554,Z2661,Z2661⟩,Z3696⟩,⟨⟨(R u1 Z817 1),(R Z5394 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u107 107),Z6464,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2786 117),(R Z7791 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3914⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4419,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1127 u94 94),Z5579,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u112 Z2058 112),(R Z6878 u46 46),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R Z4700 u124 124),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1347,Z5856,Z1347,Z1347⟩,⟨(R u112 (R u79 Z2437 79) 112),Z7335,(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,Z3441⟩,⟨⟨(R u68 Z592 68),Z5178,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u79 Z1591 79),Z6186,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2691,Z7637,Z2691,Z2691⟩,Z3741⟩,⟨⟨Z908,(R Z5416 u124 124),Z908,Z908⟩,⟨(R u68 Z1859 68),(R Z6530 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2844 117),(R Z7832 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z4174⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4522,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1182,Z5686,Z1182,Z1182⟩,⟨(R (R (R u42 (R Z2159 u41 41) 42) u46 46) u58 58),Z7009,(R (R (R u42 (R Z2159 u41 41) 42) u46 46) u58 58),(R (R (R u42 (R Z2159 u41 41) 42) u46 46) u58 58)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z353 4),(R Z4726 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1387,Z5954,Z1387,Z1387⟩,⟨(R u112 (R Z2503 u80 80) 112),(R (R Z7433 u64 64) u80 80),(R u112 (R Z2503 u80 80) 112),(R u112 (R Z2503 u80 80) 112)⟩,Z3559⟩,⟨⟨(R u78 Z635 78),Z5316,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z6302 u80 80),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨(R u53 Z2731 53),(R Z7672 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3823⟩,⟨⟨Z970,Z5456,Z970,Z970⟩,⟨(R u117 Z1911 117),Z6634,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2903,Z4282⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4626,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1265 121),Z5726,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u43 Z2252 43),Z7092,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3319⟩,⟨⟨(R u65 Z422 65),Z5087,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1423,Z6030,Z1423,Z1423⟩,⟨(R Z2582 u58 58),(R (R Z7483 u46 46) u80 80),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3639⟩,⟨⟨(R u79 Z744 79),Z5355,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1741,(R Z6386 u46 46),Z1741,Z1741⟩,⟨(R u53 Z2754 53),(R Z7717 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3863⟩,⟨⟨(R u68 Z1012 68),Z5505,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1973,(R Z6692 u46 46),Z1973,Z1973⟩,(R u121 Z2937 121),Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4391,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,Z5561,Z1082,Z1082⟩,⟨Z2026,(R Z6805 u64 64),Z2026,Z2026⟩,(R u57 Z3014 57)⟩,⟨⟨(R Z249 u14 14),(R Z4681 u124 124),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1330,Z5827,Z1330,Z1330⟩,⟨(R u112 (R u78 Z2390 78) 112),Z7235,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,Z3384⟩,⟨⟨(R u4 Z555 4),Z5130,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u30 Z1507 30),Z6138,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2666,(R Z7561 u46 46),Z2666,Z2666⟩,Z3712⟩,⟨⟨Z859,Z5404,Z859,Z859⟩,⟨(R u4 Z1828 4),Z6474,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2806,Z7805,Z2806,Z2806⟩,Z4126⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4482,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z1160 87),Z5583,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u112 Z2067 112),(R Z6934 u80 80),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u79 Z322 79),Z4706,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1358,(R Z5861 u124 124),Z1358,Z1358⟩,⟨(R u112 Z2481 112),(R Z7342 u64 64),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3471⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5182,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u79 Z1595 79),(R Z6218 u46 46),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2714 u124 124),Z7653,(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3776⟩,⟨⟨Z916,Z5423,Z916,Z916⟩,⟨(R u68 Z1864 68),Z6578,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 (R u87 Z2848 87) 117),(R (R Z7839 u46 46) u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩,(R Z4178 u124 124)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4533,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1211 87),Z5696,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u43 Z2195 43),(R Z7026 u64 64),(R u43 Z2195 43),(R u43 Z2195 43)⟩,Z3247⟩,⟨⟨(R u68 Z372 68),Z4730,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1393,Z5974,Z1393,Z1393⟩,⟨Z2507,(R Z7441 u80 80),Z2507,Z2507⟩,Z3574⟩,⟨⟨(R u78 Z683 78),Z5323,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1663 1),(R Z6322 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2737 117),Z7679,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3829⟩,⟨⟨(R u4 Z980 4),Z5482,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1924,(R Z6649 u64 64),Z1924,Z1924⟩,Z2907,Z4294⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4634,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1274 121),Z5730,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2318 u41 41) u46 46),(R Z7117 u64 64),(R (R Z2318 u41 41) u46 46),(R (R Z2318 u41 41) u46 46)⟩,Z3337⟩,⟨⟨(R u65 Z431 65),Z5094,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1444 u124 124),Z6050,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2602,(R Z7511 u64 64),Z2602,Z2602⟩,Z3671⟩,⟨⟨(R u79 Z748 79),(R Z5360 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1762 u106 106),Z6414,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2758 53),(R Z7726 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3874⟩,⟨⟨Z1023,Z5521,Z1023,Z1023⟩,⟨Z1977,(R Z6705 u64 64),Z1977,Z1977⟩,(R u121 Z2943 121),Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4406,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u30 Z1093 30),Z5565,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2030,(R Z6828 u64 64),Z2030,Z2030⟩,(R u121 Z3040 121)⟩,⟨⟨(R Z254 u14 14),Z4688,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1337 u94 94),(R Z5832 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u43 Z2413 43),Z7245,(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3413⟩,⟨⟨(R u4 Z563 4),Z5137,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z6154 u46 46),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2674,Z7570,Z2674,Z2674⟩,Z3718⟩,⟨⟨Z882,Z5408,Z882,Z882⟩,⟨(R u4 Z1836 4),(R Z6491 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2817 53),(R (R Z7814 u46 46) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4142⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4498,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z1164 87),Z5655,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u112 Z2073 112),Z6973,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u4 Z339 4),Z4718,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1372,(R Z5866 u124 124),Z1372,Z1372⟩,⟨(R u112 Z2486 112),(R Z7423 u80 80),(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3491⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z5187 u124 124),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z6238,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨(R Z2718 u124 124),(R Z7659 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3784⟩,⟨⟨Z941,(R Z5428 u124 124),Z941,Z941⟩,⟨(R u53 Z1879 53),(R Z6600 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2878,(R (R Z7845 u46 46) u64 64),Z2878,Z2878⟩,Z4186⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4540,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1224,Z5700,Z1224,Z1224⟩,⟨(R u43 Z2207 43),Z7048,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3261⟩,⟨⟨Z387,Z5074,Z387,Z387⟩,⟨Z1398,Z5985,Z1398,Z1398⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7457 u46 46) u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3593⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z5329,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u65 Z1694 65),(R Z6342 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2742 117),Z7699,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3837⟩,⟨⟨(R u4 Z989 4),Z5486,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1945 u46 46),Z6666,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2911,(R Z4302 u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4640 u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1280 121),(R Z5740 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2344,(R Z7127 u64 64),Z2344,Z2344⟩,Z3352⟩,⟨⟨(R Z461 u14 14),(R Z5099 u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u30 Z1450 30),Z6074,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2611,(R Z7518 u46 46),Z2611,Z2611⟩,Z3680⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z5367,(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u43 Z1770 43),(R Z6434 u46 46),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u53 Z2762 53),Z7773,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3878⟩,⟨⟨(R Z1044 u23 23),Z5528,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1985,Z6734,Z1985,Z1985⟩,(R u121 Z2979 121),(R Z4357 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4414,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1123 u94 94),Z5575,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2052 u48 48),(R Z6859 u46 46),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨Z270,Z4694,Z270,Z270⟩,⟨Z1341,(R Z5836 u124 124),Z1341,Z1341⟩,⟨(R u112 Z2430 112),(R Z7287 u46 46),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3424⟩,⟨⟨(R u68 Z580 68),Z5168,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1557 32),Z6170,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2681,(R Z7617 u64 64),Z2681,Z2681⟩,Z3735⟩,⟨⟨Z895,(R Z5412 u124 124),Z895,Z895⟩,⟨(R u68 Z1851 68),Z6514,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2834 117),(R Z7827 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z4160⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4506,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z1178 87),Z5681,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u121 Z2128 121),Z6977,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u4 Z346 4),(R Z4722 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1377,(R Z5870 u124 124),Z1377,Z1377⟩,⟨(R u112 Z2494 112),(R Z7428 u80 80),(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3500⟩,⟨⟨(R u78 Z631 78),(R Z5191 u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1611 32),(R Z6278 u46 46),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2725 53),(R Z7666 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3799⟩,⟨⟨(R u87 Z956 87),Z5448,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u117 Z1903 117),(R Z6614 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2893,Z4258⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4546,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1242 57),Z5704,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u43 (R Z2213 u41 41) 43),Z7084,(R u43 (R Z2213 u41 41) 43),(R u43 (R Z2213 u41 41) 43)⟩,(R u112 Z3298 112)⟩,⟨⟨(R u1 Z404 1),Z5082,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u32 Z1412 32),Z6010,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2560,(R (R Z7473 u64 64) u80 80),Z2560,Z2560⟩,Z3620⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5336,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1712,Z6358,Z1712,Z1712⟩,⟨(R u117 Z2748 117),(R Z7708 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3859⟩,⟨⟨(R u68 Z1004 68),Z5498,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1957,Z6678,Z1957,Z1957⟩,(R u121 Z2932 121),Z4309⟩⟩,⟨⟨⟨(R u1 Z187 1),Z4646,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1296,Z5748,Z1296,Z1296⟩,⟨(R u112 Z2376 112),(R (R Z7169 u46 46) u64 64),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3359⟩,⟨⟨Z493,Z5104,Z493,Z493⟩,⟨(R Z1496 u94 94),Z6090,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2635,(R Z7545 u64 64),Z2635,Z2635⟩,Z3689⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z5372,(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨Z1803,(R Z6448 u64 64),Z1803,Z1803⟩,⟨(R u117 Z2782 117),(R Z7787 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3883⟩,⟨⟨(R u117 Z1059 117),Z5534,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2001,Z6767,Z2001,Z2001⟩,(R u57 Z3000 57),Z4364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4380,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1069 117),Z5540,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2021,Z6801,Z2021,Z2021⟩,(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨(R u65 Z212 65),Z4676,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1312 u58 58),Z5823,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u78 Z2384 78),Z7231,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3378⟩,⟨⟨(R u4 Z548 4),Z5113,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z6118,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2662,(R Z7556 u64 64),Z2662,Z2662⟩,Z3707⟩,⟨⟨(R u1 Z825 1),Z5395,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1817 u107 107),Z6466,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2787 117),(R (R Z7793 u46 46) u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3950⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4420,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1128 u94 94),Z5580,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2059,(R (R Z6880 u46 46) u64 64),Z2059,Z2059⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z303 u15 15),Z4701,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1349,Z5858,Z1349,Z1349⟩,⟨(R u79 Z2442 79),Z7337,(R u79 Z2442 79),(R u79 Z2442 79)⟩,Z3446⟩,⟨⟨Z599,Z5179,Z599,Z599⟩,⟨Z1592,Z6202,Z1592,Z1592⟩,⟨Z2693,Z7640,Z2693,Z2693⟩,Z3756⟩,⟨⟨Z911,Z5417,Z911,Z911⟩,⟨(R u68 Z1860 68),(R Z6531 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7833 u46 46),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,Z4175⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4524,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1197 32),Z5693,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R u42 (R Z2160 u41 41) 42) u58 58),Z7010,(R (R u42 (R Z2160 u41 41) 42) u58 58),(R (R u42 (R Z2160 u41 41) 42) u58 58)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u68 Z361 68),(R Z4727 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1389,Z5958,Z1389,Z1389⟩,⟨(R u112 (R Z2504 u80 80) 112),(R Z7435 u80 80),(R u112 (R Z2504 u80 80) 112),(R u112 (R Z2504 u80 80) 112)⟩,Z3560⟩,⟨⟨(R u79 Z638 79),Z5319,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z6306 u80 80),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R u53 Z2732 53),Z7673,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3826⟩,⟨⟨(R u4 Z973 4),Z5458,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1913 117),(R Z6638 u46 46),(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2904,Z4284⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4629,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1268 121),Z5727,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u42 Z2258 42),Z7112,(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3321⟩,⟨⟨(R u65 Z424 65),Z5088,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1441 u96 96),Z6034,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2583,(R (R (R Z7485 u46 46) u64 64) u80 80),Z2583,Z2583⟩,Z3641⟩,⟨⟨(R u79 Z745 79),Z5357,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1744,Z6394,Z1744,Z1744⟩,⟨(R u53 Z2755 53),(R Z7722 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3866⟩,⟨⟨(R u68 Z1013 68),(R Z5506 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1974,(R Z6694 u46 46),Z1974,Z1974⟩,(R u121 Z2938 121),Z4315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4392,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u30 Z1087 30),Z5562,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2027,Z6820,Z2027,Z2027⟩,(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨(R Z250 u14 14),(R Z4682 u124 124),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1334,(R Z5829 u124 124),Z1334,Z1334⟩,⟨(R u78 Z2394 78),(R Z7237 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3385⟩,⟨⟨(R u4 Z557 4),Z5134,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u30 Z1509 30),Z6142,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2667,(R (R Z7563 u46 46) u64 64),Z2667,Z2667⟩,Z3713⟩,⟨⟨Z864,(R Z5405 u124 124),Z864,Z864⟩,⟨(R u4 Z1831 4),(R Z6478 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2807 53),(R Z7808 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4130⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4490,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z1161 87),(R Z5584 u124 124),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2068,(R Z6940 u80 80),Z2068,Z2068⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z4708,(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨Z1363,Z5862,Z1363,Z1363⟩,⟨(R u112 Z2482 112),(R Z7382 u64 64),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3472⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z5183,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u87 (R u79 Z1596 79) 87),Z6222,(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨Z2715,Z7654,Z2715,Z2715⟩,Z3778⟩,⟨⟨Z917,Z5425,Z917,Z917⟩,⟨Z1865,Z6582,Z1865,Z1865⟩,⟨Z2859,(R Z7841 u64 64),Z2859,Z2859⟩,(R Z4180 u124 124)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4534,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1212 87),Z5697,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u43 Z2196 43),(R Z7030 u64 64),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3258⟩,⟨⟨(R u68 Z373 68),Z4731,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1394,Z5978,Z1394,Z1394⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7443 u64 64) u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3575⟩,⟨⟨(R u78 Z685 78),Z5325,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1680 u41 41),(R Z6326 u80 80),(R Z1680 u41 41),(R Z1680 u41 41)⟩,⟨(R u117 Z2738 117),(R Z7681 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3830⟩,⟨⟨(R u4 Z984 4),Z5483,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1925,(R Z6652 u64 64),Z1925,Z1925⟩,Z2908,Z4296⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4636,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1276 121),Z5731,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2320 u41 41) u46 46),Z7120,(R (R Z2320 u41 41) u46 46),(R (R Z2320 u41 41) u46 46)⟩,Z3339⟩,⟨⟨Z436,Z5096,Z436,Z436⟩,⟨(R (R Z1445 u96 96) u124 124),Z6054,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2607,Z7514,Z2607,Z2607⟩,Z3674⟩,⟨⟨(R u79 Z749 79),Z5361,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1763 u106 106),Z6418,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2759 53),(R Z7727 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3875⟩,⟨⟨(R u53 Z1030 53),Z5524,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1981,(R Z6706 u64 64),Z1981,Z1981⟩,(R u121 Z2944 121),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4408,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1105,Z5572,Z1105,Z1105⟩,⟨Z2033,Z6831,Z2033,Z2033⟩,Z3060⟩,⟨⟨(R u78 Z262 78),Z4690,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1338,Z5833,Z1338,Z1338⟩,⟨Z2415,(R Z7264 u64 64),Z2415,Z2415⟩,Z3417⟩,⟨⟨(R u4 Z564 4),Z5140,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u30 Z1518 30),Z6158,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2677,Z7576,Z2677,Z2677⟩,Z3719⟩,⟨⟨Z885,(R Z5409 u124 124),Z885,Z885⟩,⟨(R u4 Z1837 4),Z6498,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2818 53),(R Z7816 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4146⟩⟩,⟨⟨⟨Z88,(R Z4501 u124 124),Z88,Z88⟩,⟨(R u87 Z1172 87),Z5658,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u112 Z2076 112),Z6974,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3205⟩,⟨⟨(R u4 Z340 4),Z4719,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1373,(R Z5867 u124 124),Z1373,Z1373⟩,⟨(R u112 Z2488 112),(R Z7425 u80 80),(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3493⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z5188,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u32 (R u30 Z1607 30) 32),Z6242,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨(R u53 Z2721 53),Z7661,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3786⟩,⟨⟨(R Z942 u23 23),Z5429,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u53 Z1885 53),Z6602,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2880 u64 64),(R (R Z7850 u46 46) u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4188⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4541 u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1234 u96 96),Z5701,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u43 Z2208 43),(R Z7070 u80 80),(R u43 Z2208 43),(R u43 Z2208 43)⟩,Z3263⟩,⟨⟨(R u1 Z389 1),Z5076,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1399 32),Z5998,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7460 u64 64) u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3596⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z5332,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u65 Z1698 65),(R (R Z6346 u64 64) u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2744 117),Z7700,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3839⟩,⟨⟨(R u4 Z990 4),Z5487,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1947,(R Z6669 u64 64),Z1947,Z1947⟩,(R (R u57 (R Z2929 u41 41) 57) u58 58),(R Z4304 u124 124)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4642,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1288,Z5741,Z1288,Z1288⟩,⟨Z2345,Z7142,Z2345,Z2345⟩,Z3353⟩,⟨⟨(R u78 Z472 78),Z5100,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u30 Z1455 30),Z6078,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2613,(R Z7538 u64 64),Z2613,Z2613⟩,Z3682⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z5369,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨Z1771,Z6438,Z1771,Z1771⟩,⟨(R u53 Z2763 53),(R Z7775 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3880⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),(R Z5529 u124 124),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1986,Z6737,Z1986,Z1986⟩,(R u121 Z2981 121),(R Z4358 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4416,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1124 u94 94),Z5576,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2053,Z6861,Z2053,Z2053⟩,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u78 Z274 78),Z4696,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1343,Z5837,Z1343,Z1343⟩,⟨(R u112 (R u79 Z2431 79) 112),(R (R Z7289 u46 46) u64 64),(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩,Z3425⟩,⟨⟨(R u68 Z581 68),(R Z5169 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1560 32),(R Z6174 u80 80),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2683,(R Z7622 u64 64),Z2683,Z2683⟩,Z3737⟩,⟨⟨Z897,Z5413,Z897,Z897⟩,⟨(R u68 Z1853 68),(R Z6518 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2835 117),(R Z7828 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z4166⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4508,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 Z1179 87),Z5683,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6979,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u4 Z347 4),(R Z4723 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1379,Z5871,Z1379,Z1379⟩,⟨(R u112 Z2497 112),(R Z7429 u80 80),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3503⟩,⟨⟨(R u78 Z632 78),Z5192,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1612 32),Z6286,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u53 Z2726 53),Z7667,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3801⟩,⟨⟨Z958,(R Z5451 u124 124),Z958,Z958⟩,⟨(R u117 Z1905 117),Z6618,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2894,Z4260⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4548,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1244 57),(R Z5705 u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u43 (R Z2215 u41 41) 43),Z7087,(R u43 (R Z2215 u41 41) 43),(R u43 (R Z2215 u41 41) 43)⟩,(R u112 Z3304 112)⟩,⟨⟨(R u65 Z415 65),Z5084,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1413 32),Z6018,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2573,(R (R Z7478 u64 64) u80 80),Z2573,Z2573⟩,Z3621⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R Z5337 u124 124),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R u42 Z1729 42),Z6366,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u117 Z2751 117),(R Z7711 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3860⟩,⟨⟨(R u68 Z1006 68),Z5499,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1968,Z6682,Z1968,Z1968⟩,(R u121 Z2933 121),Z4310⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4647,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u30 Z1299 30),Z5749,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u112 Z2377 112),(R Z7190 u80 80),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3372⟩,⟨⟨(R Z514 u15 15),Z5107,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1497 u94 94),Z6094,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2639,(R Z7551 u64 64),Z2639,Z2639⟩,Z3690⟩,⟨⟨(R u79 Z757 79),Z5391,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1813 u107 107),Z6450,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2783 117),Z7788,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3884⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),Z5536,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2003,(R Z6781 u80 80),Z2003,Z2003⟩,(R u57 Z3001 57),Z4366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4389,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1076,Z5541,Z1076,Z1076⟩,⟨Z2024,(R Z6802 u46 46),Z2024,Z2024⟩,(R u57 Z3012 57)⟩,⟨⟨Z225,Z4678,Z225,Z225⟩,⟨Z1317,Z5824,Z1317,Z1317⟩,⟨(R u112 Z2388 112),Z7232,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3380⟩,⟨⟨(R u4 Z551 4),Z5114,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z6122,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2663,(R Z7557 u46 46),Z2663,Z2663⟩,Z3708⟩,⟨⟨(R u65 Z840 65),Z5396,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z6470,Z1818,Z1818⟩,⟨(R u117 Z2788 117),Z7797,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3954⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4470,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z1157 87),(R Z5581 u124 124),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u112 Z2061 112),(R Z6882 u64 64),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z4702,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨Z1350,Z5859,Z1350,Z1350⟩,⟨(R u79 Z2443 79),Z7338,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3469⟩,⟨⟨Z618,(R Z5180 u124 124),Z618,Z618⟩,⟨(R u87 (R u79 Z1593 79) 87),Z6206,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2699,Z7641,Z2699,Z2699⟩,Z3763⟩,⟨⟨Z913,Z5419,Z913,Z913⟩,⟨(R u68 Z1862 68),Z6570,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2846 117),(R Z7836 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z4176⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4530,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u32 Z1202 32),Z5694,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58),Z7013,(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58),(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u68 Z366 68),(R Z4728 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1390,Z5962,Z1390,Z1390⟩,⟨(R u112 (R Z2505 u80 80) 112),(R Z7438 u80 80),(R u112 (R Z2505 u80 80) 112),(R u112 (R Z2505 u80 80) 112)⟩,Z3566⟩,⟨⟨(R u79 Z640 79),Z5321,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 Z1623 32),(R Z6314 u80 80),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2735 53),Z7675,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3827⟩,⟨⟨(R u4 Z976 4),(R Z5461 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1914 117),Z6642,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2905,Z4290⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4630,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1270 121),Z5728,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),Z7113,(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,Z3323⟩,⟨⟨(R u65 Z428 65),Z5090,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z6042 u80 80),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R Z2584 u58 58),(R (R Z7488 u64 64) u80 80),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3645⟩,⟨⟨(R u79 Z746 79),Z5358,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1760 u106 106),(R Z6398 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2756 53),(R Z7723 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3868⟩,⟨⟨(R u68 Z1015 68),(R Z5507 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1975,(R (R Z6697 u46 46) u64 64),Z1975,Z1975⟩,(R u121 Z2939 121),Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4398,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,(R Z5563 u124 124),Z1088,Z1088⟩,⟨Z2028,Z6823,Z2028,Z2028⟩,(R u121 Z3036 121)⟩,⟨⟨Z251,(R Z4684 u124 124),Z251,Z251⟩,⟨(R Z1335 u94 94),Z5830,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2401,Z7241,Z2401,Z2401⟩,Z3386⟩,⟨⟨(R u4 Z560 4),(R Z5135 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z6146,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2668,(R Z7566 u64 64),Z2668,Z2668⟩,Z3715⟩,⟨⟨Z873,Z5406,Z873,Z873⟩,⟨(R u4 Z1833 4),(R Z6489 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2808 53),Z7810,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4132⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4493,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z1162 87),(R Z5585 u124 124),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R u112 Z2070 112),(R (R Z6945 u64 64) u80 80),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z334,Z4714,Z334,Z334⟩,⟨Z1364,Z5864,Z1364,Z1364⟩,⟨(R u112 Z2483 112),(R Z7387 u64 64),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3475⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z5185,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u87 Z1597 87),Z6226,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R Z2716 u124 124),Z7655,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3780⟩,⟨⟨(R Z938 u23 23),Z5426,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1871,Z6594,Z1871,Z1871⟩,⟨Z2865,(R Z7842 u64 64),Z2865,Z2865⟩,Z4182⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4536,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1215 87),Z5698,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u43 Z2198 43),(R Z7035 u64 64),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3259⟩,⟨⟨(R u68 Z379 68),Z4732,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1395 32),Z5982,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7455 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3581⟩,⟨⟨(R u78 Z687 78),Z5326,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1689 65),(R Z6330 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2740 117),(R (R Z7684 u46 46) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3833⟩,⟨⟨(R u4 Z986 4),Z5484,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1936,Z6654,Z1936,Z1936⟩,Z2909,Z4300⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4637 u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1277 121),Z5738,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2321 u41 41),Z7122,(R Z2321 u41 41),(R Z2321 u41 41)⟩,Z3341⟩,⟨⟨Z440,Z5097,Z440,Z440⟩,⟨(R (R Z1446 u96 96) u124 124),Z6058,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2608,Z7516,Z2608,Z2608⟩,Z3675⟩,⟨⟨(R u79 Z750 79),Z5362,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1764 u106 106),Z6422,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2760 53),(R (R Z7729 u46 46) u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3876⟩,⟨⟨(R u53 Z1032 53),Z5526,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1982,(R Z6710 u64 64),Z1982,Z1982⟩,(R u121 Z2945 121),Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4409 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,Z5573,Z1114,Z1114⟩,⟨Z2040,(R Z6838 u64 64),Z2040,Z2040⟩,Z3061⟩,⟨⟨(R u78 Z263 78),Z4692,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1339 u94 94),Z5834,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u43 Z2418 43),(R Z7277 u64 64),(R u43 Z2418 43),(R u43 Z2418 43)⟩,Z3418⟩,⟨⟨(R u4 Z566 4),Z5146,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1553,Z6162,Z1553,Z1553⟩,⟨Z2679,Z7586,Z2679,Z2679⟩,Z3721⟩,⟨⟨Z887,Z5410,Z887,Z887⟩,⟨(R u4 Z1838 4),Z6502,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2820 53),(R Z7819 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4148⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4502 u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z1176 87),Z5661,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2079,Z6975,Z2079,Z2079⟩,(R Z3206 u94 94)⟩,⟨⟨(R u4 Z341 4),Z4720,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1374,Z5868,Z1374,Z1374⟩,⟨(R u112 Z2491 112),(R Z7426 u80 80),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3495⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z5189,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z6250,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u53 Z2722 53),Z7662,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3787⟩,⟨⟨Z952,Z5430,Z952,Z952⟩,⟨(R u53 Z1888 53),Z6606,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2881 u64 64),(R (R Z7851 u46 46) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4254⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4542 u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1235,(R Z5702 u124 124),Z1235,Z1235⟩,⟨(R u43 (R Z2210 u41 41) 43),(R Z7077 u80 80),(R u43 (R Z2210 u41 41) 43),(R u43 (R Z2210 u41 41) 43)⟩,Z3292⟩,⟨⟨(R u1 Z392 1),Z5077,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1401 32),Z6002,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7464 u46 46) u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3613⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z5334,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R u65 Z1700 65),(R (R Z6348 u64 64) u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2745 117),Z7702,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3854⟩,⟨⟨(R u68 Z999 68),Z5494,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1948 u46 46),(R Z6670 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z2930 121),Z4306⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4644,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1290,Z5746,Z1290,Z1290⟩,⟨Z2346,(R Z7144 u64 64),Z2346,Z2346⟩,Z3355⟩,⟨⟨(R u78 Z478 78),Z5101,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1473,Z6082,Z1473,Z1473⟩,⟨Z2623,(R Z7542 u46 46),Z2623,Z2623⟩,Z3684⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R Z5370 u124 124),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u43 Z1782 43),Z6442,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u117 Z2780 117),(R Z7781 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3881⟩,⟨⟨(R u117 Z1056 117),Z5530,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1995,(R Z6744 u46 46),Z1995,Z1995⟩,(R (R Z2998 u106 106) u124 124),(R Z4360 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4417,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1125,Z5577,Z1125,Z1125⟩,⟨(R Z2055 u48 48),(R Z6868 u64 64),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨Z277,(R Z4697 u124 124),Z277,Z277⟩,⟨Z1344,(R Z5854 u124 124),Z1344,Z1344⟩,⟨(R u112 Z2435 112),(R Z7292 u64 64),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3427⟩,⟨⟨(R u68 Z586 68),Z5170,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1566,Z6178,Z1566,Z1566⟩,⟨Z2684,Z7634,Z2684,Z2684⟩,Z3738⟩,⟨⟨Z899,Z5414,Z899,Z899⟩,⟨(R u68 Z1854 68),Z6526,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R (R Z7829 u46 46) u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩,Z4169⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4510,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z1180 87),(R Z5684 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u42 Z2151 42),(R Z6981 u64 64),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3211⟩,⟨⟨(R u4 Z351 4),(R Z4724 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1384,(R Z5872 u124 124),Z1384,Z1384⟩,⟨(R u112 Z2501 112),(R (R Z7430 u46 46) u80 80),(R u112 Z2501 112),(R u112 Z2501 112)⟩,Z3505⟩,⟨⟨(R u78 Z633 78),Z5313,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1614 32),(R Z6294 u80 80),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2728 53),Z7668,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3803⟩,⟨⟨(R u87 Z961 87),Z5452,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u117 Z1907 117),Z6622,(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2900,Z4270⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4550,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1248 57),(R Z5706 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,Z7089,Z2242,Z2242⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u65 Z418 65),(R Z5085 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1418,Z6022,Z1418,Z1418⟩,⟨Z2576,(R (R Z7479 u46 46) u80 80),Z2576,Z2576⟩,Z3629⟩,⟨⟨(R u79 Z742 79),Z5338,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1735,Z6370,Z1735,Z1735⟩,⟨(R u117 Z2752 117),Z7713,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3861⟩,⟨⟨(R u68 Z1008 68),Z5501,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1971,(R Z6686 u64 64),Z1971,Z1971⟩,(R u121 Z2934 121),Z4311⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4648,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u30 Z1300 30),(R Z5750 u124 124),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z7197 u80 80),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3373⟩,⟨⟨(R u79 Z525 79),Z5109,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R Z1498 u94 94),(R Z6098 u64 64),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2649,Z7552,Z2649,Z2649⟩,Z3691⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z5392,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1814,Z6451,Z1814,Z1814⟩,⟨(R u117 Z2784 117),Z7789,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3885⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),Z5537,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2005,(R Z6787 u80 80),Z2005,Z2005⟩,(R u57 (R u43 Z3002 43) 57),Z4368⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24603 ok24603)
